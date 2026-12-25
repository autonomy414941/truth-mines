/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.ModularKernel
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Unimodularity of the adelic general linear group and its norm-one subgroup -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix MeasureTheory MeasureTheory.Measure Set Topology Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Pointwise NNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section Modular
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The modular character is continuous. Test by a single continuous bump of
positive integral; locally its right translates have uniformly compact support. -/
theorem continuous_real_modularCharacter : Continuous fun g : G => (modularCharacterFun g : ℝ) := by
  let μ := Measure.haar (G := G)
  obtain ⟨f,hf,hpos,h1⟩ : ∃ f : C(G,ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  have hI := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) hf hpos h1
  have he (g : G) : (modularCharacterFun g : ℝ) = (∫ x, f (x*g) ∂μ) / ∫ x, f x ∂μ := by
    rw [modularCharacterFun_eq_haarScalarFactor μ,
      haarScalarFactor_eq_integral_div _ _ f.continuous hf hI.ne',
      integral_map (measurable_mul_const g).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [he]
  apply Continuous.div_const
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨C,hC,hn⟩ := exists_compact_mem_nhds g
  apply ContinuousWithinAt.continuousAt _ hn
  apply ContinuousOn.continuousWithinAt _ (mem_of_mem_nhds hn)
  apply continuousOn_integral_of_compact_support (k := tsupport f * C⁻¹) (hf.mul hC.inv)
  · exact (f.continuous.comp (continuous_snd.mul continuous_fst)).continuousOn
  · intro p x hp hx
    by_contra h
    apply hx
    exact ⟨x*p, subset_closure h, p⁻¹, by simpa using hp, by simp⟩

end Modular

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

instance locallyCompact_normOneGL (n : ℕ) : LocallyCompactSpace (normOneGL n K) :=
  (isClosed_normOneGL (K := K) n).locallyCompactSpace

instance secondCountable_normOneGL (n : ℕ) : SecondCountableTopology (normOneGL n K) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

open Classical in
private def cutPlaces (x : RestrictedAdelicGL n K) (s : Finset (Place K)) : RestrictedAdelicGL n K :=
  ⟨fun v => if v ∈ s then x v else 1, by
    filter_upwards [x.property] with v hv
    split <;> first | exact hv | exact (placeGLSubgroup n v).one_mem⟩

private theorem tendsto_cutPlaces (x : RestrictedAdelicGL n K) :
    Tendsto (cutPlaces x) atTop (𝓝 x) := by
  classical
  apply (RProd.tendsto_iff (fun v => by
    cases v with
    | inf w => rw [placeGLSubgroup_inf,Subgroup.coe_top]; exact isOpen_univ
    | fin w => exact finitePlaceIntegralSubgroup_isOpen _ _)).mpr
  refine ⟨fun v => ?_, {v | x v ∈ placeGLSubgroup n v}, x.property, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({v} : Finset (Place K))] with s hs
    change x v = if v ∈ s then x v else 1
    rw [ite_eq_left (hs (show v ∈ ({v} : Finset (Place K)) by simp))]
  · exact .of_forall fun s v hv => by
      change (if v ∈ s then x v else 1) ∈ placeGLSubgroup n v
      split <;> first | exact hv | exact (placeGLSubgroup n v).one_mem

private theorem adelic_character_trivial
    (φ : AdelicGL n K →* Multiplicative ℝ) (hc : Continuous fun x => (φ x).toAdd)
    (hs : ∀ (v : Place K) (u : v.Completionˣ),
      φ (placeGLEmbed n v (GeneralLinearGroup.scalar (Fin n) u)) = 1) (g : AdelicGL n K) :
    φ g = 1 := by
  classical
  let e := adelicGLRestrictedProductEquiv n K
  let ψ := φ.comp e.symm.toMonoidHom
  let x := e g
  have hloc (v : Place K) (u : PlaceGL n v) : φ (placeGLEmbed n v u) = 1 :=
    character_trivial_of_scalar (φ.comp (placeGLEmbed n v)) (hs v) u
  have small (s : Finset (Place K)) : ψ (cutPlaces x s) = 1 := by
    induction s using Finset.induction_on with
    | empty =>
      have hu : cutPlaces x ∅ = 1 := by ext v; simp [cutPlaces]
      rw [hu,map_one]
    | @insert v s hs' ih =>
      let k := RestrictedProduct.mulSingleMonoidHom (G := PlaceGL n) (placeGLSubgroup n) v (x v)
      have hcut : cutPlaces x (insert v s) = k * cutPlaces x s := by
        apply Subtype.ext
        funext w
        change (if w ∈ insert v s then x w else 1) =
          RestrictedProduct.mulSingle (placeGLSubgroup n) v (x v) w * (if w ∈ s then x w else 1)
        by_cases hw : w = v
        · subst w
          simp [hs']
        · rw [RestrictedProduct.mulSingle_eq_of_ne (G := PlaceGL n) (placeGLSubgroup n) (x v) hw]
          simp [hw]
      rw [hcut,map_mul,ih,mul_one]
      exact hloc v (x v)
  have hc' : IsClosed {z : RestrictedAdelicGL n K | (ψ z).toAdd = 0} :=
    isClosed_eq (hc.comp e.symm.continuous) continuous_const
  have hmem := hc'.mem_of_tendsto (tendsto_cutPlaces x) (Eventually.of_forall small)
  change (φ (e.symm (e g))).toAdd = 0 at hmem
  rw [e.symm_apply_apply] at hmem
  exact hmem

private theorem singleScalar_commutes (v : Place K) (u : v.Completionˣ) (g : AdelicGL n K) :
    Commute (placeGLEmbed n v (GeneralLinearGroup.scalar (Fin n) u)) g := by
  apply (adelicGLRestrictedProductEquiv n K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval n w (_ * _) = adelicGLEval n w (_ * _)
  rw [map_mul,map_mul]
  by_cases h : w = v
  · subst w
    rw [adelicGLEval_placeGLEmbed_same]
    exact GeneralLinearGroup.scalar_commute _ _
  · rw [adelicGLEval_placeGLEmbed_ne n h]
    simp

private def logModular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : G →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log ((modularCharacter g : ℝ≥0) : ℝ))
  map_one' := by simp
  map_mul' g h := by
    change Real.log _ = Real.log _ + Real.log _
    rw [map_mul, NNReal.coe_mul, Real.log_mul]
    · exact_mod_cast (modularCharacterFun_pos g).ne'
    · exact_mod_cast (modularCharacterFun_pos h).ne'

private theorem logModular_central {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (z : G) (hz : ∀ x : G, x*z = z*x) : logModular z = 1 := by
  change Real.log (modularCharacterFun z : ℝ) = 0
  let μ := Measure.haar (G := G)
  have he : μ.map (· * z) = μ := by rw [funext hz, map_mul_left_eq_self]
  have hsf (ν : Measure G) [ν.IsHaarMeasure] (h : ν = μ) : haarScalarFactor ν μ = 1 := by
    subst ν
    exact haarScalarFactor_self μ
  rw [modularCharacterFun_eq_haarScalarFactor μ, hsf _ he]
  simp

private theorem continuous_logModular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Continuous fun g : G => (logModular g).toAdd :=
  (continuous_real_modularCharacter (G := G)).log (fun g => by exact_mod_cast (modularCharacterFun_pos g).ne')

private theorem modular_one_of_log {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {g : G} (h : logModular g = 1) : modularCharacterFun g = 1 := by
  change Real.log (modularCharacterFun g : ℝ) = 0 at h
  apply NNReal.coe_injective
  rw [← Real.exp_log (show (0:ℝ) < (modularCharacterFun g : ℝ) by exact_mod_cast modularCharacterFun_pos g),h]
  simp

/-- Adelic GL is unimodular in every rank over every number field. -/
theorem modularCharacter_adelicGL (g : AdelicGL n K) : modularCharacterFun g = 1 := by
  apply modular_one_of_log
  apply adelic_character_trivial _ continuous_logModular _ g
  intro v u
  exact logModular_central _ (fun x => (singleScalar_commutes v u x).eq.symm)

/-- The determinant-module-one adelic matrix group is itself unimodular,
not merely unimodular on its rational subgroup. -/
theorem modularCharacter_normOneGL (g : normOneGL n K) : modularCharacterFun g = 1 := by
  cases n with
  | zero =>
    have he : g = 1 := Subsingleton.elim _ _
    rw [he,modularCharacterFun_map_one]
  | succ m =>
    let π := normOneProjection (K := K) (Nat.succ_pos m)
    let φ := (logModular (G := normOneGL (m+1) K)).comp π
    have h (v : Place K) (u : v.Completionˣ) :
        φ (placeGLEmbed (m+1) v (GeneralLinearGroup.scalar (Fin (m+1)) u)) = 1 := by
      change logModular (G := normOneGL (m+1) K) (π _) = 1
      apply logModular_central
      intro x
      have e := (singleScalar_commutes v u x.val).map π
      rw [show π x.val = x from normOneProjection_normOne _ x] at e
      exact e.eq.symm
    have e := adelic_character_trivial φ ((continuous_logModular (G := normOneGL (m+1) K)).comp (continuous_normOneProjection (K := K) (Nat.succ_pos m))) h g.val
    change logModular (π g.val) = 1 at e
    rw [show π g.val = g from normOneProjection_normOne _ g] at e
    exact modular_one_of_log e

theorem polish_of_lcsc_group (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] : PolishSpace G := by
  let := IsTopologicalGroup.leftUniformSpace G
  let : IsLeftUniformGroup G := ⟨rfl⟩
  let : CompleteSpace G := IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have : (_root_.uniformity G).IsCountablyGenerated := by
    change (Filter.comap (fun p : G × G => p.1⁻¹ * p.2) (nhds (1:G))).IsCountablyGenerated
    infer_instance
  infer_instance

private theorem rightHaar_of_modular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (h : ∀ g : G, modularCharacterFun g = 1) : μ.IsMulRightInvariant := by
  let : PolishSpace G := polish_of_lcsc_group G
  have : SigmaCompactSpace G := inferInstance
  have : SigmaFinite μ := inferInstance
  have : μ.InnerRegular := inferInstance
  exact ⟨fun g => by rw [map_right_mul_eq_modularCharacterFun_smul, h, one_smul]⟩

instance adelicGL_haar_right (μ : Measure (AdelicGL n K)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := rightHaar_of_modular μ modularCharacter_adelicGL

instance normOneGL_haar_right (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := rightHaar_of_modular μ modularCharacter_normOneGL

end TruthMines.Core.NumberTheory.Automorphic.Global
