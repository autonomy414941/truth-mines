module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.IntegralUnitBall
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootWindow

/-!
# Raw rank-one kernel integrability on the true root cutoffs
-/

@[expose] public section

open Set Metric MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)

def simpleRawWeight (r : ℂ) : Fv → ℂ :=
  Function.extend (Units.val : Fvˣ → Fv)
    (fun a => q^v.ord a * r^(-v.ord a)) (fun _ => 0)

theorem simpleRawWeight_unit (r : ℂ) (a : Fvˣ) :
    simpleRawWeight v r (a:Fv) = q^v.ord a * r^(-v.ord a) :=
  (Place.fin v).measurableEmbedding_val.injective.extend_apply _ _ a

theorem simpleRawWeight_zero (r : ℂ) : simpleRawWeight v r 0 = 0 := by
  unfold simpleRawWeight
  rw [Function.extend_apply']
  rintro ⟨a,ha⟩
  exact a.ne_zero ha

theorem simpleRawWeight_measurable (r : ℂ) : Measurable (simpleRawWeight v r) := by
  have h : Measurable (fun k : ℤ => q^k*r^(-k)) := measurable_of_countable _
  exact (Place.fin v).measurableEmbedding_val.measurable_extend (h.comp v.continuous_ord.measurable)
    measurable_const

private theorem densityDmul_integrable_iff (f : Fv → ℂ) :
    Integrable (fun a : Fvˣ => f a.val) (Place.fin v).densityDmul ↔
      Integrable (fun x : Fv => ((Place.fin v).moduleCharacter x)⁻¹ • f x) (Place.fin v).dx := by
  let P := Place.fin v
  let w : Fvˣ → ℝ≥0∞ := fun x => ENNReal.ofReal ((P.moduleCharacter x.val)⁻¹)
  have hw : Measurable w := (ENNReal.continuous_ofReal.comp P.continuous_inv_moduleCharacter).measurable
  have hfin : ∀ᵐ x ∂P.unitsDx, w x < ∞ := Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  change Integrable (fun a : Fvˣ => f a.val) (P.unitsDx.withDensity w) ↔ _
  rw [integrable_withDensity_iff_integrable_smul' hw hfin, ← P.map_unitsDx,
    P.measurableEmbedding_val.integrable_map_iff]
  apply integrable_congr
  apply Filter.Eventually.of_forall
  intro a
  change (w a).toReal • f a.val = (P.moduleCharacter a.val)⁻¹ • f a.val
  rw [show (w a).toReal = (P.moduleCharacter a.val)⁻¹ from
    ENNReal.toReal_ofReal (inv_pos.mpr (P.moduleCharacter_pos a)).le]

theorem additiveHaar_inv_weighted_integrable (f : Fv → ℂ) :
    Integrable (fun x : Fv => ((Place.fin v).moduleCharacter x)⁻¹ • f x⁻¹) μ ↔
      Integrable (fun x : Fv => ((Place.fin v).moduleCharacter x)⁻¹ • f x) μ := by
  simp only [unitAdditiveHaar,
    integrable_inv_smul_measure (finitePlace_dx_integers_ne_zero v)
      (finitePlace_dx_integers_ne_top v)]
  rw [← densityDmul_integrable_iff v (fun x => f x⁻¹),← densityDmul_integrable_iff v f]
  simpa only [Function.comp_def,Units.val_inv_eq_inv_val] using
    (Measure.measurePreserving_inv (Place.fin v).densityDmul).integrable_comp_emb
      (Homeomorph.inv Fvˣ).measurableEmbedding (g := fun a : Fvˣ => f a.val)

theorem simpleRawWeight_cutoff_integrable {n : ℕ} {i j : Fin n} (α : Fin n → ℂˣ)
    (h : IsSimpleRoot i j) (hr : ‖(α i : ℂ)/α j‖<1) (m : ℕ) :
    Integrable (fun x : Fv =>
      if x⁻¹ ∈ rootCutoff v m then simpleRawWeight v ((α i : ℂ)/α j) x else 0) μ := by
  let r : ℂ := (α i : ℂ)/α j
  let k := simpleRawWeight v r
  let f := simpleIntertwiningKernel v α h 1
  let C := max (v.asIdeal.absNorm : ℝ) (max 1 ‖r⁻¹‖)
  let D := C^m*C^m
  have hC : 1≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : 0≤D := by positivity
  have hDint : Integrable ((closedBall (0:Fv) 1).indicator (fun _ => D)) μ := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact (continuous_const : Continuous (fun _x : Fv => D)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint := simpleIntertwiningKernel_integrable_one v α h hr
  apply (hDint.add hint.norm).mono'
  · have hset : MeasurableSet {x : Fv | x⁻¹ ∈ rootCutoff v m} := by
      change MeasurableSet ((fun x : Fv => x⁻¹) ⁻¹' (rootCutoff v m : Set Fv))
      have he : (rootCutoff v m : Set Fv) = closedBall 0 (v.step^m) := by
        ext x; simp only [mem_closedBall,dist_zero_right]; rfl
      rw [he]
      exact measurable_inv measurableSet_closedBall
    exact ((simpleRawWeight_measurable v r).ite hset measurable_const).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    change ‖(if x⁻¹∈rootCutoff v m then k x else 0 : ℂ)‖ ≤
      (closedBall (0:Fv) 1).indicator (fun _ => D) x + ‖f x‖
    have hnon : 0≤(closedBall (0:Fv) 1).indicator (fun _ => D) x := by
      by_cases hx : x∈closedBall (0:Fv) 1 <;> simp [hx,hD]
    by_cases hwin : x⁻¹∈rootCutoff v m
    · rw [ite_eq_left hwin]
      by_cases hx : x=0
      · subst x
        simp [k,simpleRawWeight_zero]
        exact add_nonneg hD (norm_nonneg _)
      let a : Fvˣ := Units.mk0 x hx
      have hka : k x = q^v.ord a * r^(-v.ord a) := simpleRawWeight_unit v r a
      by_cases hO : x∈closedBall (0:Fv) 1
      · have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hO
        have hmod : ‖x‖ = v.step^(-v.ord a) := v.norm_eq a
        have hinv : ‖x⁻¹‖ = v.step^v.ord a := by
          change ‖(a : Fv)⁻¹‖ = _
          simpa only [Units.val_inv_eq_inv_val,v.ord_inv,neg_neg] using v.norm_eq a⁻¹
        have hlow : 0 ≤ v.ord a := by
          have hh : v.step^(-v.ord a) ≤ v.step^(0:ℤ) := by simpa only [← hmod,zpow_zero] using hxnorm
          have hl := (zpow_right_strictMono₀ v.one_lt_step).le_iff_le.mp hh
          omega
        have hhigh : v.ord a ≤ (m:ℤ) := by
          change ‖x⁻¹‖ ≤ v.step^m at hwin
          apply (zpow_right_strictMono₀ v.one_lt_step).le_iff_le.mp
          simpa only [← hinv,zpow_natCast] using hwin
        let t := (v.ord a).toNat
        have ht : (t:ℤ) = v.ord a := Int.toNat_of_nonneg hlow
        have htt : t≤m := by omega
        rw [Set.indicator_of_mem hO]
        have hn : ‖k x‖ = (v.asIdeal.absNorm : ℝ)^t * ‖r⁻¹‖^t := by
          rw [hka,← ht,_root_.zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,norm_mul,norm_pow,norm_pow]
          simp
        have hq : (v.asIdeal.absNorm : ℝ) ^ t ≤ C ^ m :=
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
            ((pow_right_mono₀ hC) htt)
        have hrb : ‖r⁻¹‖^t ≤ C^m :=
          (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) _).trans
            ((pow_right_mono₀ hC) htt)
        exact (hn.le.trans (mul_le_mul hq hrb (by positivity) (by positivity))).trans (le_add_of_nonneg_right (norm_nonneg (f x)))
      · rw [Set.indicator_of_notMem hO,zero_add,hka]
        have hgt : 1<‖(a:Fv)‖ := by
          change 1<‖x‖
          exact lt_of_not_ge (fun hh => hO (by simpa only [mem_closedBall,dist_zero_right] using hh))
        exact (congrArg norm (simpleIntertwiningKernel_nonintegral v α h a hgt).symm).le
    · rw [ite_eq_right hwin,norm_zero]
      exact add_nonneg hnon (norm_nonneg _)

end Spherical
