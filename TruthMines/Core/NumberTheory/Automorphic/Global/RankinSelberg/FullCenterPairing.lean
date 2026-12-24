/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralDisintegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue

/-! # The equal-rank integral on the genuine full central quotient
This is the classical Jacquet–Shalika integral in its range of convergence and,
away from its possible poles, its meromorphic continuation with the normalized kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Topology MeasureTheory Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.MeasureTheory.InverseCoset

open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open Filter
open scoped ComplexConjugate

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

section ActualIntegral
variable {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
variable (Φ : (Fin n → Adele K) → ℂ) (ω : CFT.Hecke K) (f h : GlobalRapidInput μ) (s : ℂ)

def rsCenterProduct (g : AdelicGL n K) : ℂ :=
  (f.toFun g * starRingEnd ℂ (h.toFun g)) * mirabolicEisenstein Φ ω g s

omit [μ.IsHaarMeasure] in
theorem rsCenterProduct_invariant (u : (rationalNormOneGL n K).range) (g : normOneGL n K) :
    rsCenterProduct Φ ω f h s ((u.val*g).val) = rsCenterProduct Φ ω f h s g.val := by
  obtain ⟨γ,hγ⟩ := u.property
  rw [← hγ]
  change (f.toFun (rationalGL n K γ * g.val) * starRingEnd ℂ (h.toFun (rationalGL n K γ * g.val))) *
    mirabolicEisenstein Φ ω (rationalGL n K γ * g.val) s = _
  rw [f.automorphic_left,h.automorphic_left,mirabolicEisenstein_rationalGL_left]; rfl

def rsNormOneIntegrand : normOneAutomorphicQuotient n K → ℂ :=
  descend _ (fun g : normOneGL n K => rsCenterProduct Φ ω f h s g.val)
    (rsCenterProduct_invariant Φ ω f h s)

omit [μ.IsHaarMeasure] in
private theorem rsCenterProduct_raw (hn : 0 < n) (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a : Idele K, ∀ g : normOneGL n K,
      rsCenterProduct Φ ω f h s g.val =
      ((f.toFun g.val * starRingEnd ℂ (h.toFun g.val)) * mirabolicCompletedNum Φ ω g.val a s) /
        mirabolicDenom n ω a s := by
  obtain ⟨a,ha,hd⟩ := exists_mirabolicDenom_ne hn ω s hs
  refine ⟨a,fun g => ?_⟩
  have e : mirabolicEisenstein Φ ω g.val s = mirabolicRaw Φ ω g.val a s := by
    have hr := ((analyticAt_mirabolicCompletedNum hΦ ω g.val a s).div
      (analyticAt_mirabolicDenom n ω a s) hd).continuousAt
    have hl := (mirabolicEisenstein_analyticAt hn hΦ ω g.val s hs).continuousAt
    exact tendsto_nhds_unique (hl.tendsto.mono_left nhdsWithin_le_nhds)
      ((hr.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (mirabolicEisenstein_eventuallyEq_raw hn hΦ ω g.val ha s).symm)
  rw [rsCenterProduct,e,mirabolicRaw,mul_div_assoc]

private theorem rsNormOneIntegrand_meas_int (hn : 0 < n) (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1) :
    Measurable (rsNormOneIntegrand Φ ω f h s) ∧
    Integrable (rsNormOneIntegrand Φ ω f h s) (normOneAutomorphicMeasure n μ) := by
  obtain ⟨a,ha⟩ := rsCenterProduct_raw Φ ω f h s hn hΦ hs
  have hm : Measurable (fun g : normOneGL n K => rsCenterProduct Φ ω f h s g.val) := by
    simp_rw [ha]
    exact ((f.continuous_on_norm_one.mul (Complex.continuous_conj.comp h.continuous_on_norm_one)).measurable.mul
      ((measurable_mirabolicCompletedNum_adelicGL hΦ ω a s).comp measurable_subtype_coe)).div_const _
  have hi : IntegrableOn (fun g : normOneGL n K => rsCenterProduct Φ ω f h s g.val)
      (exactDomain (rationalNormOneGL n K).range) μ := by
    simp_rw [ha]
    exact (integrableOn_globalRankinSelbergNum_integrand hΦ ω f h a s).div_const _
  have hm' : Measurable (rsNormOneIntegrand Φ ω f h s) := measurable_descend _ hm _
  refine ⟨hm',?_⟩
  change Integrable _ ((μ.restrict _).map (inverseCoset (rationalNormOneGL n K).range))
  apply (integrable_map_measure hm'.aestronglyMeasurable (measurable_inverseCoset _).aemeasurable).mpr
  simpa only [IntegrableOn,Function.comp_def,rsNormOneIntegrand,descend_inverseCoset] using hi

/-- The full central quotient integrand, normalized by the true compact idele class. -/
def rsFullCenterIntegrand [CompactSpace (normOneIdeleClass K)] (hn : 0 < n) :
    fullCenterQuotient n K → ℂ := fullCenterAverage hn (rsNormOneIntegrand Φ ω f h s)

omit [μ.IsHaarMeasure] in
private theorem rsCenterProduct_scalar (hn : 0 < n)
    (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (ω₁ ω₂ : Idele K →* Circle)
    (hf : ∀ t g, f.toFun (scalarAdelicGL n t * g) = (ω₁ t : ℂ) * f.toFun g)
    (hh : ∀ t g, h.toFun (scalarAdelicGL n t * g) = (ω₂ t : ℂ) * h.toFun g)
    (hc : ∀ t, (ω₁ t : ℂ) * starRingEnd ℂ (ω₂ t : ℂ) = (ω t : ℂ))
    (t : Idele K) (x : AdelicGL n K) :
    rsCenterProduct Φ ω f h s (scalarAdelicGL n t * x) = rsCenterProduct Φ ω f h s x := by
  unfold rsCenterProduct
  rw [hf,hh,map_mul,mirabolicEisenstein_scalarAdelicGL hn hΦ ω]
  calc _ = ((ω₁ t : ℂ) * starRingEnd ℂ (ω₂ t : ℂ)) * (ω t : ℂ)⁻¹ *
        ((f.toFun x * starRingEnd ℂ (h.toFun x)) * mirabolicEisenstein Φ ω x s) := by ring
    _ = _ := by rw [hc,mul_inv_cancel₀ (show (ω t : ℂ) ≠ 0 by exact_mod_cast ω.ne_zero t),one_mul]

omit [μ.IsHaarMeasure] in
private theorem rsFullCenterIntegrand_eq_normOneExtension [CompactSpace (normOneIdeleClass K)]
    (hn : 0 < n)
    (F : AdelicGL n K → ℂ)
    (hF : ∀ g : normOneGL n K, F g.val = rsCenterProduct Φ ω f h s g.val)
    (hcentral : ∀ t g, F (scalarAdelicGL n t * g) = F g)
    (g : normOneGL n K) :
    rsFullCenterIntegrand Φ ω f h s hn (inverseCoset (rationalFullCenter n K) g.val) = F g.val := by
  rw [← normOneToFullCenter_inverseCoset hn g,rsFullCenterIntegrand,fullCenterAverage_on_normOne]
  unfold centerOrbitAverage
  have eq (c : normOneIdeleClass K) : rsNormOneIntegrand Φ ω f h s
      (compactCenterTranslate n c (inverseCoset (rationalNormOneGL n K).range g)) =
        F g.val := by
    induction c using Quotient.ind' with | _ t =>
      rw [compactCenterTranslate_inverseCoset,rsNormOneIntegrand,descend_inverseCoset]
      exact (hF (unitIdeleScalar n t⁻¹ * g)).symm.trans
        (hcentral (t⁻¹).val g.val)
  simp_rw [eq]; simp

omit [μ.IsHaarMeasure] in
/-- A central-invariant extension of the determinant-one-modulus integrand is the
classical full quotient integrand on every representative. Both the ordinary and
imaginary-norm twisted integrals use this same compact-fiber descent. -/
private theorem rsFullCenterIntegrand_eq_extension [CompactSpace (normOneIdeleClass K)] (hn : 0 < n)
    (F : AdelicGL n K → ℂ)
    (hF : ∀ g : normOneGL n K, F g.val = rsCenterProduct Φ ω f h s g.val)
    (hcentral : ∀ t g, F (scalarAdelicGL n t * g) = F g)
    (g : AdelicGL n K) :
    rsFullCenterIntegrand Φ ω f h s hn (inverseCoset (rationalFullCenter n K) g) = F g := by
  let x := normOneProjection hn g
  let t := Real.log (determinantModulus n K g)
  let z : Idele K := realCenterIdele (t / (Module.finrank ℚ K * n))
  have hg : scalarAdelicGL n z * x.val = g := by
    change splitCenter n t * (g * (splitCenter n t)⁻¹) = g
    rw [← mul_assoc,splitCenter_central n t g,mul_assoc,mul_inv_cancel,mul_one]
  rw [← normOneToFullCenter_projection hn g, normOneToFullCenter_inverseCoset,
    rsFullCenterIntegrand_eq_normOneExtension Φ ω f h s hn F hF hcentral]
  exact (hcentral z x.val).symm.trans (congrArg F hg)

/-- The meromorphic pairing agrees, away from the possible poles, with integration
on the actual full central adelic quotient. With the compatible central characters
the integrand is precisely the classical product on representatives. -/
private theorem globalRankinSelberg_eq_fullCenter_average [CompactSpace (normOneIdeleClass K)]
    (hn : 0 < n) (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1) :
    globalRankinSelberg Φ ω f h s =
      ∫ z, rsFullCenterIntegrand Φ ω f h s hn z ∂fullCenterAutomorphicMeasure hn μ := by
  obtain ⟨hm,hi⟩ := rsNormOneIntegrand_meas_int Φ ω f h s hn hΦ hs
  rw [rsFullCenterIntegrand,integral_fullCenterAverage hn μ hm hi,
    globalRankinSelberg_eq_integral_mirabolicEisenstein hn hΦ ω f h hs,
    normOneAutomorphicMeasure,leftQuotientMeasure,
    integral_map (measurable_inverseCoset _).aemeasurable hm.aestronglyMeasurable]
  simp only [rsNormOneIntegrand,descend_inverseCoset,rsCenterProduct]

/-- Integrate a central-invariant pointwise extension of the norm-one product over
the full quotient. The value is independent of the displayed representative. -/
theorem globalRankinSelberg_eq_fullCenter_extension [CompactSpace (normOneIdeleClass K)]
    (hn : 0 < n) (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1)
    (F : AdelicGL n K → ℂ)
    (hF : ∀ g : normOneGL n K, F g.val = rsCenterProduct Φ ω f h s g.val)
    (hcentral : ∀ t g, F (scalarAdelicGL n t * g) = F g) :
    globalRankinSelberg Φ ω f h s =
      ∫ q : fullCenterQuotient n K, F q.out⁻¹ ∂fullCenterAutomorphicMeasure hn μ := by
  rw [globalRankinSelberg_eq_fullCenter_average Φ ω f h s hn hΦ hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  simpa only [inverseCoset_out_inv] using
    rsFullCenterIntegrand_eq_extension Φ ω f h s hn F hF hcentral q.out⁻¹

/-- Jacquet–Shalika's integral on the genuine full-center quotient. With matching
central characters the integrand is the ordinary product on representatives, not
a separately specified average or an arbitrary test on the full quotient. -/
theorem globalRankinSelberg_eq_fullCenter_integral [CompactSpace (normOneIdeleClass K)]
    (hn : 0 < n) (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1)
    (ω₁ ω₂ : Idele K →* Circle)
    (hf : ∀ t g, f.toFun (scalarAdelicGL n t * g) = (ω₁ t : ℂ) * f.toFun g)
    (hh : ∀ t g, h.toFun (scalarAdelicGL n t * g) = (ω₂ t : ℂ) * h.toFun g)
    (hc : ∀ t, (ω₁ t : ℂ) * starRingEnd ℂ (ω₂ t : ℂ) = (ω t : ℂ)) :
    globalRankinSelberg Φ ω f h s =
      ∫ q : fullCenterQuotient n K,
        (f.toFun q.out⁻¹ * starRingEnd ℂ (h.toFun q.out⁻¹)) * mirabolicEisenstein Φ ω q.out⁻¹ s
          ∂fullCenterAutomorphicMeasure hn μ :=
  globalRankinSelberg_eq_fullCenter_extension Φ ω f h s hn hΦ hs _ (fun _ => rfl)
    (rsCenterProduct_scalar Φ ω f h s hn hΦ ω₁ ω₂ hf hh hc)

end ActualIntegral
end TruthMines.Core.NumberTheory.Automorphic.Global
