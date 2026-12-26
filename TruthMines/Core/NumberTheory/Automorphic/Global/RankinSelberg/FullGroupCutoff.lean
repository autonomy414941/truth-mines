/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.UnipotentProductHaar
public import TruthMines.Core.MeasureTheory.RestrictedWeilCutoff
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Restricted-product Weil cutoff on the full adelic linear group -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Set Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "P" => Pattern.full n
local notation "Hloc" v => Pattern.grp (Pattern.full n) (Place.Completion v)

attribute [local instance] placeGL_secondCountable placeGL_locallyCompact

theorem exists_placeWeilCutoff (n : ℕ) (v : Place K) :
    ∃ c : PlaceGL n v → ℝ≥0∞, Measurable c ∧ (∀ g,c g<∞) ∧
      (∀ g,(∫⁻ u : (Pattern.full n).grp v.Completion,
        c (u.val*g) ∂placeUnipotentHaar n v)=1) ∧
      (placeUnipotentHaar n v ((placeGLSubgroup n v).comap
        ((Pattern.full n).grp v.Completion).subtype : Set _) = 1 →
        ∀ g∈placeGLSubgroup n v,c g=1) := by
  let H := (Pattern.full n).grp v.Completion
  let L := placeGLSubgroup n v
  let η := placeUnipotentHaar n v
  have hH : IsClosed (H : Set (PlaceGL n v)) := isClosed_patternGrp _
  by_cases hm : η (L.comap H.subtype : Set H)=1
  · obtain ⟨c,hc,hf,hc1,hL⟩ := exists_finite_normalizedCutoff_reference H L η hH
      (placeGLSubgroup_isOpen n v) hm
    exact ⟨c,hc,hf,hc1,fun _=>hL⟩
  · obtain ⟨c,hc,hf,hc1⟩ := exists_finite_normalizedCutoff H η hH
    exact ⟨c,hc,hf,hc1,fun h=>(hm h).elim⟩

def placeWeilCutoff (n : ℕ) (v : Place K) : PlaceGL n v→ℝ≥0∞ :=
  (exists_placeWeilCutoff n v).choose

theorem measurable_placeWeilCutoff (n : ℕ) (v : Place K) :
    Measurable (placeWeilCutoff n v) := (exists_placeWeilCutoff n v).choose_spec.1

theorem placeWeilCutoff_lt_top (n : ℕ) (v : Place K) (g : PlaceGL n v) :
    placeWeilCutoff n v g<∞ := (exists_placeWeilCutoff n v).choose_spec.2.1 g

theorem lintegral_placeWeilCutoff (n : ℕ) (v : Place K) (g : PlaceGL n v) :
    (∫⁻ u : (Pattern.full n).grp v.Completion, placeWeilCutoff n v (u.val*g)
        ∂placeUnipotentHaar n v)=1 := (exists_placeWeilCutoff n v).choose_spec.2.2.1 g

theorem placeWeilCutoff_reference_of_dx (n : ℕ) (v : FinPlace K)
    (hv : (Place.fin v).dx (Place.fin v).subring=1) :
    ∀ g∈placeGLSubgroup n (.fin v),placeWeilCutoff n (.fin v) g=1 := by
  apply (exists_placeWeilCutoff n (.fin v)).choose_spec.2.2.2
  rw [placeUnipotentHaar_eq_finite v hv,placeGLSubgroup_fin]
  exact finitePlaceUnipotentHaar_unitMass (n:=n) (v:=v)

theorem eventually_placeWeilCutoff_reference (n : ℕ) :
    ∀ᶠ v : Place K in cofinite,∀ g∈placeGLSubgroup n v, placeWeilCutoff n v g=1 := by
  apply Place.eventually_iff_fin.mpr
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K:=K))] with v hv
  exact placeWeilCutoff_reference_of_dx n v hv

/-- The actual adelic normalized cutoff is the restricted product
of normalized local fiber cutoffs. -/
def adelicGLWeilCutoff (n : ℕ) (g : AdelicGL n K) : ℝ≥0∞ :=
  ∏ᶠ v : Place K, placeWeilCutoff n v (adelicGLEval n v g)

private theorem adelicGLWeilCutoff_eventually_one (n : ℕ) (g : AdelicGL n K) :
    ∀ᶠ v : Place K in cofinite,placeWeilCutoff n v (adelicGLEval n v g)=1 := by
  filter_upwards [eventually_placeWeilCutoff_reference (K:=K) n,
    (adelicGLToPlaces g).property] with v hv hg
  exact hv _ hg

theorem measurable_adelicGLWeilCutoff (n : ℕ) :
    Measurable (adelicGLWeilCutoff (K:=K) n) := by
  let f (S : Finset (Place K)) (g : AdelicGL n K) :=
    ∏ v ∈ S,placeWeilCutoff n v (adelicGLEval n v g)
  apply ENNReal.measurable_of_tendsto' (u:=atTop) (f:=f)
  · intro S
    exact Finset.measurable_prod _ fun v _ => (measurable_placeWeilCutoff n v).comp
      (((RestrictedProduct.continuous_eval v).comp
        (adelicGLRestrictedProductEquiv n K).continuous).measurable)
  · rw [tendsto_pi_nhds]
    intro g
    have h := adelicGLWeilCutoff_eventually_one n g
    have hfin : (Function.mulSupport
        (fun v : Place K=>placeWeilCutoff n v (adelicGLEval n v g))).Finite :=
      Filter.eventually_cofinite.mp h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS
    exact finprod_eq_prod_of_mulSupport_subset _ (fun v hv=>hS (hfin.mem_toFinset.mpr hv))

theorem adelicGLWeilCutoff_lt_top (n : ℕ) (g : AdelicGL n K) :
    adelicGLWeilCutoff n g<∞ := by
  apply lt_top_iff_ne_top.mpr
  unfold adelicGLWeilCutoff
  exact finprod_induction (·≠∞) ENNReal.one_ne_top
    (fun _ _ => ENNReal.mul_ne_top) (fun v => (placeWeilCutoff_lt_top n v _).ne)

/-- The local product cutoff has fiber integral one for the literal
adelic maximal unipotent subgroup, not merely for a product of
independently selected local quotient spaces. -/
theorem lintegral_adelicGLWeilCutoff (n : ℕ) (g : AdelicGL n K) :
    (∫⁻ u : (Pattern.full n).grp (Adele K), adelicGLWeilCutoff n (u.val*g)
        ∂PatternUnipotent.adelicHaar (Pattern.full n) K)=1 := by
  let f (v : Place K) (u : (Pattern.full n).grp v.Completion) : ℝ :=
    (placeWeilCutoff n v (u.val*adelicGLEval n v g)).toReal
  have hfm (v : Place K) : Measurable
      (fun u : (Pattern.full n).grp v.Completion =>
        placeWeilCutoff n v (u.val*adelicGLEval n v g)) :=
    (measurable_placeWeilCutoff n v).comp (measurable_subtype_coe.mul measurable_const)
  have hfi (v : Place K) : Integrable (f v) (placeUnipotentHaar n v) :=
    integrable_toReal_of_lintegral_ne_top (hfm v).aemeasurable
      (by rw [lintegral_placeWeilCutoff]; exact ENNReal.one_ne_top)
  have hf1 (v : Place K) : (∫ u,f v u ∂placeUnipotentHaar n v)=1 := by
    rw [show (fun u=>f v u)=(fun u=>
      (placeWeilCutoff n v (u.val*adelicGLEval n v g)).toReal) from rfl,
      integral_toReal (hfm v).aemeasurable
        (.of_forall fun u=>placeWeilCutoff_lt_top n v _),
      lintegral_placeWeilCutoff,ENNReal.toReal_one]
  have hu : ∀ᶠ v : Place K in cofinite,
      ∀ (z : PatternUnipotent.Index (Pattern.full n) → v.Completion),
        z ∈ integerVec (PatternUnipotent.Index (Pattern.full n)) K v →
        f v (PatternUnipotent.grpOfCoords (Pattern.full n) z)=1 := by
    apply Place.eventually_iff_fin.mpr
    filter_upwards [Place.eventually_iff_fin.mp (eventually_placeWeilCutoff_reference (K:=K) n),
      Place.eventually_iff_fin.mp (adelicGLToPlaces g).property] with v hv hg z hz
    let u := PatternUnipotent.grpOfCoords (Pattern.full n) z
    have huK : u.val ∈ finitePlaceIntegralSubgroup n v := by
      apply (unipotent_mem_hyperspecial_iff v u).mpr
      intro j
      rw [show u.val j.val.1 j.val.2=z j from
        PatternUnipotent.grpOfCoords_apply_of_lt _ z j.property]
      exact (AddSubgroup.mem_pi _).mp hz j (Set.mem_univ _)
    have hgK : adelicGLEval n (.fin v) g ∈ placeGLSubgroup n (.fin v) := hg
    change (placeWeilCutoff n (.fin v) (u.val*adelicGLEval n (.fin v) g)).toReal=1
    rw [hv _ ((placeGLSubgroup n (.fin v)).mul_mem huK hgK),ENNReal.toReal_one]
  obtain ⟨hI,hint⟩ := adelicUnipotent_integral_normalizedProduct f hfi
    (fun _ _=>ENNReal.toReal_nonneg) hf1 hu
  have hreal (u : (Pattern.full n).grp (Adele K)) :
      (adelicGLWeilCutoff n (u.val*g)).toReal =
        ∏ᶠ v : Place K, f v (adelicUnipotentEval v u) := by
    let a (v : Place K) := placeWeilCutoff n v (adelicGLEval n v (u.val*g))
    have ha : (Function.mulSupport a).Finite :=
      Filter.eventually_cofinite.mp (adelicGLWeilCutoff_eventually_one n (u.val*g))
    have hb : (Function.mulSupport fun v=>(a v).toReal) ⊆ Function.mulSupport a := by
      intro v hv he
      exact hv (by simp [show a v=1 from he])
    have hlocal (v : Place K) : f v (adelicUnipotentEval v u)=(a v).toReal := by
      dsimp only [f,a]
      rw [adelicUnipotentEval_val,map_mul]
    simp_rw [hlocal]
    change (∏ᶠ v,a v).toReal = ∏ᶠ v,(a v).toReal
    rw [finprod_eq_prod_of_mulSupport_subset a (fun _ h=>ha.mem_toFinset.mpr h),
      finprod_eq_prod_of_mulSupport_subset (fun v=>(a v).toReal)
        (fun v h=>ha.mem_toFinset.mpr (hb h)),ENNReal.toReal_prod]
  have hnn (u : (Pattern.full n).grp (Adele K)) :
      0 ≤ ∏ᶠ v : Place K,f v (adelicUnipotentEval v u) := by
    rw [←hreal]
    exact ENNReal.toReal_nonneg
  have he (u : (Pattern.full n).grp (Adele K)) :
      adelicGLWeilCutoff n (u.val*g)=
        ENNReal.ofReal (∏ᶠ v : Place K,f v (adelicUnipotentEval v u)) := by
    rw [←hreal,ENNReal.ofReal_toReal (adelicGLWeilCutoff_lt_top n _).ne]
  rw [show (fun u : (Pattern.full n).grp (Adele K)=>adelicGLWeilCutoff n (u.val*g)) =
      (fun u=>ENNReal.ofReal (∏ᶠ v : Place K,f v (adelicUnipotentEval v u))) from funext he,
    ←ofReal_integral_eq_lintegral_ofReal hI (.of_forall hnn),hint,ENNReal.ofReal_one]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
