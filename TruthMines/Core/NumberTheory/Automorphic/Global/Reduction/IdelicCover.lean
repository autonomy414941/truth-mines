/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ParabolicHaar
public import TruthMines.Core.NumberTheory.Arith.NormOneIdeleClass
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The finite weighted idele region for the parabolic cusp -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Set Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

/-- The existing real center parametrized by the logarithm of the
idele module (rather than the common archimedean scalar). -/
abbrev moduleCenter (K : Type*) [Field K] [NumberField K] (s : ℝ) : Idele K :=
  realCenterIdele (s / Module.finrank ℚ K)

theorem moduleCenter_module (s : ℝ) : Idele.moduleCharacter (moduleCenter K s)=Real.exp s := by
  rw [moduleCenter,moduleCharacter_realCenterIdele]
  congr 1
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=K)).ne')

@[simp] theorem moduleCenter_zero : moduleCenter K 0=1 := by simp [moduleCenter]

theorem moduleCenter_add (s t : ℝ) :
    moduleCenter K (s+t)=moduleCenter K s*moduleCenter K t := by
  rw [moduleCenter,moduleCenter,moduleCenter,add_div,realCenterIdele_add]

theorem continuous_moduleCenter : Continuous (moduleCenter K) :=
  continuous_realCenterIdele.comp (continuous_id.div_const _)

/-- Compactness of the norm-one idele classes, combined with a geometric
sum in the real module direction, supplies a genuinely finite weighted
domain covering every idele of bounded module modulo principal ideles. -/
theorem exists_weighted_ideleCover (n : ℕ) (B : ℝ)
    (μ : Measure (Idele K)) [μ.IsHaarMeasure] :
    ∃ T : Set (Idele K), MeasurableSet T ∧
      (∫⁻ a in T,lineHaarWeight n a ∂μ)<⊤ ∧
      ∀ a : Idele K, Idele.moduleCharacter a≤B → ∃ α : Kˣ, Idele.diag α*a∈T := by
  obtain ⟨C,hC,hrep⟩ := exists_compact_cov_ideleNormOne K
  let F : IdeleNormOne K×ℝ→Idele K := fun p=>p.1.val*moduleCenter K p.2
  let A := F '' (C×ˢ Icc (Real.log B-1) (Real.log B))
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_moduleCenter.comp continuous_snd)
  have hAc : IsCompact A := (hC.prod isCompact_Icc).image hF
  let T (m : ℕ) : Set (Idele K) := (fun a=>moduleCenter K (-(m:ℝ))*a) '' A
  have hT (m) : IsCompact (T m) := hAc.image (continuous_const.mul continuous_id)
  let q := lineHaarWeight n (moduleCenter K (-1))
  have hq : q<1 := by
    change ENNReal.ofReal ((Idele.moduleCharacter (moduleCenter K (-1)))^(n+1))<1
    rw [moduleCenter_module]
    exact ENNReal.ofReal_lt_one.mpr (pow_lt_one₀ (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num)) (Nat.succ_ne_zero _))
  have hAfinite : (∫⁻ a in A,lineHaarWeight n a ∂μ)<⊤ := by
    obtain ⟨M,hM⟩ := hAc.bddAbove_image
      (Idele.continuous_moduleCharacter.pow (n+1)).continuousOn
    calc
      _ ≤ ∫⁻ a in A,ENNReal.ofReal M ∂μ := by
        apply setLIntegral_mono' hAc.measurableSet
        intro a ha
        exact ENNReal.ofReal_le_ofReal (hM ⟨a,ha,rfl⟩)
      _ = ENNReal.ofReal M * μ A := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAc.measure_lt_top
  have hqpow (m : ℕ) : lineHaarWeight n (moduleCenter K (-(m:ℝ)))=q^m := by
    induction m with
    | zero => simp [q,lineHaarWeight]
    | succ m ih =>
      rw [Nat.cast_succ,neg_add,moduleCenter_add,lineHaarWeight_mul,ih,pow_succ]
  have hbin (m : ℕ) : (∫⁻ a in T m,lineHaarWeight n a ∂μ) =
      q^m*(∫⁻ a in A,lineHaarWeight n a ∂μ) := by
    rw [← (measurePreserving_mul_left μ (moduleCenter K (-(m:ℝ)))).setLIntegral_comp_emb
      (MeasurableEquiv.mulLeft _).measurableEmbedding (lineHaarWeight n) A]
    simp_rw [lineHaarWeight_mul,hqpow]
    exact lintegral_const_mul _ (continuous_lineHaarWeight n).measurable
  refine ⟨⋃ m,T m,MeasurableSet.iUnion (fun m=>(hT m).measurableSet),?_,?_⟩
  · calc
      _ ≤ ∑' m,∫⁻ a in T m,lineHaarWeight n a ∂μ := lintegral_iUnion_le _ _
      _ = (∑' m,q^m)*(∫⁻ a in A,lineHaarWeight n a ∂μ) := by
        simp_rw [hbin,ENNReal.tsum_mul_right]
      _ < ⊤ := ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr hq) hAfinite
  · intro a ha
    let s := Real.log (Idele.moduleCharacter a)
    let x : IdeleNormOne K := ⟨a*(moduleCenter K s)⁻¹,by
      change Idele.moduleCharacter (a*(moduleCenter K s)⁻¹)=1
      rw [map_mul,map_inv,moduleCenter_module,Real.exp_log (Idele.moduleCharacter_pos a),
        mul_inv_cancel₀ (Idele.moduleCharacter_pos a).ne']⟩
    obtain ⟨c,hc,δ,hδ⟩ := hrep x
    have hd : Idele.diag δ=c.val⁻¹*(a*(moduleCenter K s)⁻¹) := congrArg Subtype.val hδ
    have he : Idele.diag δ⁻¹*a=c.val*moduleCenter K s := by
      rw [map_inv,hd,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
      calc
        _ = c.val*moduleCenter K s*(a⁻¹*a) := by ac_rfl
        _ = _ := by simp
    have hs : s≤Real.log B := Real.log_le_log (Idele.moduleCharacter_pos a) ha
    let m := ⌊Real.log B-s⌋₊
    have hle := Nat.floor_le (sub_nonneg.mpr hs)
    have hlt := Nat.lt_floor_add_one (Real.log B-s)
    have hi : s+(m:ℝ)∈Icc (Real.log B-1) (Real.log B) :=
      ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    refine ⟨δ⁻¹,mem_iUnion.mpr ⟨m,?_⟩⟩
    refine ⟨c.val*moduleCenter K (s+m),⟨(c,s+m),⟨hc,hi⟩,rfl⟩,?_⟩
    calc
      _ = c.val*(moduleCenter K (-(m:ℝ))*moduleCenter K (s+m)) := by
        change moduleCenter K (-(m:ℝ))*(c.val*moduleCenter K (s+m))=_
        ac_rfl
      _ = c.val*moduleCenter K s := by
        rw [← moduleCenter_add]
        rw [show -(m:ℝ)+(s+m)=s by ring]
      _ = _ := he.symm

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
