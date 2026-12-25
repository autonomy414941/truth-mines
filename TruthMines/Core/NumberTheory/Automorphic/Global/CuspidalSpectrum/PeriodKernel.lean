/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.BlockQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Filter
open scoped Classical BigOperators ENNReal Pointwise Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local instance (r : Pattern n) : SecondCountableTopology (r.grp (Adele K)) :=
  (homeomorphCoords r K).secondCountableTopology

theorem fundamentalDomain_subset_compact (r : Pattern n) :
    ∃ S : Set (r.grp (Adele K)), IsCompact S ∧ fundamentalDomain r K ⊆ S := by
  obtain ⟨S,hS,hs⟩ := (exists_compact_exact_adele_domain K).choose_spec.2.1
  let e := homeomorphCoords r K
  have hc : IsCompact (Set.pi Set.univ fun _ : Index r => S) := isCompact_univ_pi fun _ => hS
  refine ⟨e ⁻¹' (Set.pi Set.univ fun _ : Index r => S), e.isCompact_preimage.mpr hc,?_⟩
  exact fun u hu i hi => hs (hu i hi)

theorem finite_rationalSubgroup_window (r : Pattern n)
    {C : Set (r.grp (Adele K))} (hC : IsCompact C) :
    ((Subtype.val : rationalSubgroup r K → r.grp (Adele K)) ⁻¹' C).Finite := by
  have hc : IsCompact (C ∩ (rationalSubgroup r K : Set (r.grp (Adele K)))) :=
    hC.inter_right Subgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (C ∩ (rationalSubgroup r K : Set (r.grp (Adele K)))) :=
    (SetLike.isDiscrete_iff_discreteTopology.mpr
      (inferInstance : DiscreteTopology (rationalSubgroup r K))).mono inter_subset_right
  exact ((hc.finite hd).preimage Subtype.val_injective.injOn).subset
    (fun x hx => ⟨hx,x.property⟩)

def unipotentPeriod (r : Pattern n) (F : r.grp (Adele K)→ℂ) (u : r.grp (Adele K)) : ℂ :=
  ∑' γ : rationalSubgroup r K,F (γ.val*u)

theorem unipotentPeriod_invariant (r : Pattern n) (F : r.grp (Adele K)→ℂ)
    (γ : rationalSubgroup r K) (u : r.grp (Adele K)) :
    unipotentPeriod r F (γ.val*u) = unipotentPeriod r F u := by
  unfold unipotentPeriod
  simp_rw [←mul_assoc]
  exact (Equiv.mulRight γ).tsum_eq (fun z => F (z.val*u))

theorem unipotentPeriod_finite_window (r : Pattern n) {F : r.grp (Adele K)→ℂ}
    (hF : HasCompactSupport F) {L : Set (r.grp (Adele K))} (hL : IsCompact L) :
    ∃ S : Finset (rationalSubgroup r K), ∀ u∈L,∀ γ∉S,F (γ.val*u)=0 := by
  let P := (Subtype.val : rationalSubgroup r K → r.grp (Adele K)) ⁻¹' (tsupport F * L⁻¹)
  have hP : P.Finite := finite_rationalSubgroup_window r ((show IsCompact (tsupport F) from hF).mul hL.inv)
  refine ⟨hP.toFinset,?_⟩
  intro u hu γ hγ
  by_contra hh
  apply hγ
  apply hP.mem_toFinset.mpr
  change γ.val ∈ tsupport F * L⁻¹
  exact ⟨γ.val*u,subset_closure hh,u⁻¹,Set.inv_mem_inv.mpr hu,by group⟩

theorem continuous_unipotentPeriod (r : Pattern n) {F : r.grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    Continuous (unipotentPeriod r F) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let : LocallyCompactSpace (r.grp (Adele K)) := (homeomorphCoords r K).isClosedEmbedding.locallyCompactSpace
  obtain ⟨L,hL,hLu⟩ := exists_compact_mem_nhds u
  obtain ⟨S,hS⟩ := unipotentPeriod_finite_window r hs hL
  have he : ∀ v∈L,unipotentPeriod r F v=∑ γ∈S,F (γ.val*v) := by
    intro v hv
    exact tsum_eq_sum (hS v hv)
  exact (continuousAt_congr (eventually_of_mem hLu he)).2
    (continuous_finsetSum _ fun _ _=>hF.comp (continuous_const.mul continuous_id)).continuousAt

variable (b : Fin n→ℕ) (hb : Monotone b)

def radicalPeriodAverage (F : (Pattern.full n).grp (Adele K)→ℂ)
    (u : (Pattern.full n).grp (Adele K)) : ℂ :=
  ∫ v in fundamentalDomain (Pattern.ofLT b) K,
    unipotentPeriod (Pattern.full n) F (radicalInclusion b hb v*u)
    ∂adelicHaar (Pattern.ofLT b) K

theorem radicalPeriodAverage_invariant (F : (Pattern.full n).grp (Adele K)→ℂ)
    (v₀ : (Pattern.ofLT b).grp (Adele K)) (u : (Pattern.full n).grp (Adele K)) :
    radicalPeriodAverage b hb F (radicalInclusion b hb v₀*u) =
      radicalPeriodAverage b hb F u := by
  let A (v : (Pattern.ofLT b).grp (Adele K)) :=
    unipotentPeriod (Pattern.full n) F (radicalInclusion b hb v*u)
  have hper (γ : rationalSubgroup (Pattern.ofLT b) K) (v : (Pattern.ofLT b).grp (Adele K)) :
      A (γ • v) = A v := by
    change unipotentPeriod (Pattern.full n) F (radicalInclusion b hb (γ.val*v)*u) = _
    rw [map_mul,mul_assoc]
    exact unipotentPeriod_invariant (Pattern.full n) F (rationalRadicalInclusion b hb γ) _
  have hshift := setIntegral_mul_right_fundamentalDomain (Pattern.ofLT b) A hper v₀
  simpa only [A, map_mul,mul_assoc,radicalPeriodAverage] using hshift


/-- Measurable equivalence for the true product chart (without requiring a
separate product Borel-space instance). -/
def blockRadicalMeasurableEquiv : ((Pattern.ofLT b).grp (Adele K)) ×
    ((internalPattern b).grp (Adele K)) ≃ᵐ (Pattern.full n).grp (Adele K) where
  toEquiv := blockRadicalEquiv b hb
  measurable_toFun := (blockRadicalHomeomorph (R:=Adele K) b hb).continuous.measurable
  measurable_invFun :=
    (continuous_fst.comp (blockRadicalHomeomorph (R:=Adele K) b hb).symm.continuous).measurable.prodMk
      (continuous_snd.comp (blockRadicalHomeomorph (R:=Adele K) b hb).symm.continuous).measurable

/-- Integrating a function invariant by the actual radical against a cusp
function vanishes on the product fundamental domain. This uses the same
normalized constant term as the native adelic cusp predicates. -/
theorem integral_mul_cusp_vanish {φ : AdelicGL n K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ)
    (hproper : IsProperParabolicBlockFn b) (g : AdelicGL n K)
    (A : (Pattern.full n).grp (Adele K)→ℂ)
    (hinv : ∀ v u, A (radicalInclusion b hb v*u)=A u)
    (hA : Continuous A) :
    (∫ u in blockRationalDomain b hb, A u * φ (u.val*g)
      ∂adelicHaar (Pattern.full n) K) = 0 := by
  let V := (Pattern.ofLT b).grp (Adele K)
  let W := (internalPattern b).grp (Adele K)
  let vD := fundamentalDomain (Pattern.ofLT b) K
  let wD := fundamentalDomain (internalPattern b) K
  let μV := adelicHaar (Pattern.ofLT b) K
  let μW := adelicHaar (internalPattern b) K
  let μN := adelicHaar (Pattern.full n) K
  let e := blockRadicalMeasurableEquiv (K:=K) b hb
  let F (u : (Pattern.full n).grp (Adele K)) := A u*φ (u.val*g)
  let Q (vw : V×W) := F (e vw)
  have hmp : MeasurePreserving e (μV.prod μW) μN :=
    blockRadicalHomeomorph_preserving b hb
  have hres := hmp.restrict_image_emb e.measurableEmbedding (vD ×ˢ wD)
  have he : (∫ u in blockRationalDomain b hb,F u ∂μN) =
      ∫ vw in vD×ˢwD,Q vw ∂(μV.prod μW) :=
    (hres.integral_comp e.measurableEmbedding F).symm
  have hQ : Continuous Q := by
    apply (hA.mul (hφ.continuous.comp (continuous_subtype_val.mul continuous_const))).comp
    exact (blockRadicalHomeomorph (R:=Adele K) b hb).continuous
  obtain ⟨CV,hCV,hv⟩ := fundamentalDomain_subset_compact (K:=K) (Pattern.ofLT b)
  obtain ⟨CW,hCW,hw⟩ := fundamentalDomain_subset_compact (K:=K) (internalPattern b)
  have hQi : Integrable Q ((μV.restrict vD).prod (μW.restrict wD)) := by
    rw [Measure.prod_restrict]
    exact (hQ.continuousOn.integrableOn_compact (hCV.prod hCW)).mono_set (Set.prod_mono hv hw)
  change (∫ u in blockRationalDomain b hb,F u ∂μN) = 0
  rw [he,←Measure.prod_restrict,integral_prod_symm Q hQi]
  have hinner : ∀ w : W, (∫ v in vD,Q (v,w) ∂μV)=0 := by
    intro w
    have hpoint : ∀ v : V,Q (v,w)= A (internalInclusion b w)*φ (v.val*(w.val*g)) := by
      intro v
      change A (radicalInclusion b hb v*internalInclusion b w)*
        φ ((v.val*w.val)*g) = _
      rw [hinv,mul_assoc]
    simp_rw [hpoint,integral_const_mul]
    change A (internalInclusion b w)*constantTerm (Pattern.ofLT b) φ (w.val*g)=0
    rw [hφ.constantTerm_ofLT_eq_zero hproper, mul_zero]
  change (∫ w in wD, (∫ v in vD,Q (v,w) ∂μV) ∂μW)=0
  simp_rw [hinner]
  exact integral_zero _ _



theorem continuous_radicalPeriodAverage {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    Continuous (radicalPeriodAverage b hb F) := by
  let G := (Pattern.full n).grp (Adele K)
  let V := (Pattern.ofLT b).grp (Adele K)
  let D := fundamentalDomain (Pattern.ofLT b) K
  let ν := (adelicHaar (Pattern.ofLT b) K).restrict D
  let P := unipotentPeriod (Pattern.full n) F
  have hP : Continuous P := continuous_unipotentPeriod _ hF hs
  obtain ⟨C,hC,hDC⟩ := fundamentalDomain_subset_compact (K:=K) (Pattern.ofLT b)
  have hν : ν univ = 1 := by
    change ((adelicHaar (Pattern.ofLT b) K).restrict D) univ=1
    rw [Measure.restrict_apply_univ,adelicHaar_fundamentalDomain_eq_one _
      (isFundamentalDomain_fundamentalDomain _ K)]
  let : IsFiniteMeasure ν := ⟨hν.trans_lt (by norm_num)⟩
  let : LocallyCompactSpace G := (homeomorphCoords (Pattern.full n) K).isClosedEmbedding.locallyCompactSpace
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨L,hL,hLu⟩ := exists_compact_mem_nhds u
  let Q (p : V×G) := P (radicalInclusion b hb p.1*p.2)
  have hQ : Continuous Q := hP.comp
    (((continuous_radicalInclusion b hb).comp continuous_fst).mul continuous_snd)
  obtain ⟨M,hM⟩ := (hC.prod hL).exists_bound_of_continuousOn hQ.continuousOn
  change ContinuousAt (fun u => ∫ v,P (radicalInclusion b hb v*u) ∂ν) u
  apply continuousAt_of_dominated (bound:=fun _=>M)
  · exact Eventually.of_forall fun a=>(hP.comp ((continuous_radicalInclusion b hb).mul
      continuous_const)).aestronglyMeasurable
  · filter_upwards [hLu] with a ha
    have hae : ∀ᵐ v ∂ν,v∈D := ae_restrict_mem (measurableSet_fundamentalDomain _ K)
    filter_upwards [hae] with v hv
    exact hM (v,a) ⟨hDC hv,ha⟩
  · exact integrable_const _
  · exact Eventually.of_forall fun v=>(hP.comp (continuous_const.mul continuous_id)).continuousAt


end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end
