/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.CompactConvolution

/-! # Intrinsic norm-one compact-test characterization of the cusp space

The ordinary Petersson closure of continuous square-integrable cusp
functions agrees exactly with the vectors whose every genuine smooth
restricted test convolution is a continuous cusp function. This is
the norm-one convolution form of the cusp-space definition at the
beginning of Goldfeld--Jacquet §8.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory MeasureTheory.Measure NumberField Topology Filter Set
open scoped Classical ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
local notation "H" => MonoidHom.range (rationalNormOneGL n K)
local notation "π" => inverseCoset H
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
local notation "ν" => normOneAutomorphicMeasure n μ

set_option maxHeartbeats 800000 in
/-- If a scalar convolution is genuinely cuspidal, its Petersson L²
class belongs to the actual (not merely closed) space of square-integrable
continuous cusp functions. -/
theorem integratedCuspTest_mem_range_of_cuspidal (hn : 0<n)
    (T : RestrictedGLTest n K) (x : normOneL2 n μ)
    (h : IsCuspidalAutomorphicFunction
      (fun g=>quotientConvolution μ T x (π (normOneProjection hn g)))) :
    integratedCuspTest μ T x∈LinearMap.range (cuspToL2 μ) := by
  let φ : cuspidalFunctionSubmodule n K :=
    ⟨fun g=>quotientConvolution μ T x (π (normOneProjection hn g)),h⟩
  have hd (q : Q) : descentCusp φ q = quotientConvolution μ T x q := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    rw [descentCusp_inverseCoset]
    change quotientConvolution μ T x (π (normOneProjection hn g.val))=_
    rw [normOneProjection_normOne hn g]
  have hLp : MemLp (descentCusp φ) 2 ν :=
    (Lp.memLp (integratedCuspTest μ T x)).ae_eq ((integratedCuspTest_ae μ T x).trans
      (Eventually.of_forall fun q=>(hd q).symm))
  let f : squareIntegrableCusp μ := ⟨φ,hLp⟩
  refine ⟨f,?_⟩
  apply Lp.ext
  filter_upwards [cuspToL2_ae μ f,integratedCuspTest_ae μ T x] with q hq hq'
  exact hq.trans ((hd q).trans hq'.symm)

set_option maxHeartbeats 800000 in
/-- The actual norm-one cuspidal Hilbert space is characterized by the
vanishing of all parabolic constant terms of every genuine smooth
restricted test convolution, with no regularity assumption on the original
L² vector. The reverse implication is the actual approximate-identity
argument, not a closure assumption. -/
theorem mem_cuspidalHilbert_iff_test_cuspidal (hn : 0<n) (x : normOneL2 n μ) :
    x∈cuspidalHilbertSubmodule μ ↔
      ∀ T : RestrictedGLTest n K,IsCuspidalAutomorphicFunction
        (fun g=>quotientConvolution μ T x (π (normOneProjection hn g))) := by
  constructor
  · exact fun hx T=>closedCuspConvolution_cuspidal μ hn T x hx
  · intro h
    change x∈closure (LinearMap.range (cuspToL2 μ) : Set (normOneL2 n μ))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨T,c,_,_,_,ha⟩ := exists_restrictedTest_approx_action μ hn
      (normOneRightRegular μ) (normOneRightRegular_strongContinuous μ) x hε
    obtain ⟨f,hf⟩ := integratedCuspTest_mem_range_of_cuspidal μ hn T x (h T)
    have hnorm : ‖((c:ℂ)⁻¹) • integratedCuspTest μ T x-x‖<ε := ha
    refine ⟨((c:ℂ)⁻¹) • integratedCuspTest μ T x,?_,?_⟩
    · exact ⟨((c:ℂ)⁻¹) • f,by rw [map_smul,hf]⟩
    · rw [dist_comm,dist_eq_norm]
      exact hnorm

end TruthMines.Core.NumberTheory.Automorphic.Global
end
