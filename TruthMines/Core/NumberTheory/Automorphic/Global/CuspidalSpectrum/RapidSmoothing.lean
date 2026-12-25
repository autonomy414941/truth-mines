/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.SmoothingIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
local notation "N" => Pattern.grp (Pattern.full (r+1)) (Adele K)
local notation "D" => normOneTorus (r+1) K
local notation "L" => compactNormOne (r+1) K
local notation "G" => normOneGL (r+1) K
local notation "Gₐ" => AdelicGL (r+1) K
local notation "Q" => (D×N)×L
local instance : SecondCountableTopology N := (homeomorphCoords (Pattern.full (r+1)) K).secondCountableTopology
local instance : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance : SecondCountableTopology D := Topology.IsEmbedding.subtypeVal.secondCountableTopology

set_option maxHeartbeats 1200000 in
/-- Goldfeld--Jacquet, §8, rapid cuspidal smoothing: the genuine compact
smooth convolution has arbitrary decay in the full simple-root product
on Siegel sets. The constant is uniform over all cuspidal vectors, whose
only norm on the right is the ordinary quotient L1 norm. -/
theorem cuspConvolution_rapid_on_siegel
    (hr : 0<r) (μ : Measure G) [μ.IsHaarMeasure]
    (T : RestrictedGLTest (r+1) K)
    {U : Set N} {V : Set (Fin (r+1)→Idele K)} (hU : IsCompact U) (hV : IsCompact V)
    (c : ℝ) (m : ℕ) :
    ∃ E≥0,∀ φ : squareIntegrableCusp μ,
      ∀ g : G,∀ u∈U,∀ (q : D),q.val∈V →
        ∀ (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0),
        (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
        ∀ k₀∈adelicCompactGL (r+1) K,g.val=u.val*ideleDiag q.val*siegelDiagonal s*k₀ →
        ‖cuspConvolution μ T φ.val.val g.val‖ₑ ≤
          ENNReal.ofReal E *
            (∫⁻ z,‖descentCusp φ.val z‖ₑ ∂normOneAutomorphicMeasure (r+1) μ) *
              ENNReal.ofReal ((chamberBeta s^m)⁻¹) := by
  let : LocallyCompactSpace D := (isClosed_normOneTorus (n:=r+1) (K:=K)).locallyCompactSpace
  let : LocallyCompactSpace L := (isCompact_compactNormOne (K:=K) (r+1)).isClosed.locallyCompactSpace
  let : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_compactNormOne (K:=K) (r+1))
  let μD : Measure D := Measure.haar
  let μL : Measure L := Measure.haar
  let : μD.IsHaarMeasure := by unfold μD;infer_instance
  let : μL.IsHaarMeasure := by unfold μL;infer_instance
  let : SigmaFinite μD := IsHaarMeasure.sigmaFinite μD
  let : SigmaFinite μL := IsHaarMeasure.sigmaFinite μL
  obtain ⟨c₀,hc₀,hc₀t,hμ⟩ := normOne_iwasawa_measure μ μD μL
  let v := Fintype.card (PositiveRoot r)
  obtain ⟨C,hC,E₀,hE₀,hK⟩ := corrected_cuspKernel_uniform T hU hV c (m+v)
  obtain ⟨W,hW,hWsub⟩ := compact_all_block_domains (K:=K) (r:=r)
  obtain ⟨V',hV',d,hshell⟩ := torusShell_siegel hC c
  obtain ⟨M,hM⟩ := siegel_lintegral_multiplicity (U:=W) (T:=V') μ d hW hV'
  let E₁ := Real.exp (2*((r+1:ℕ):ℝ)*max 0 (-c))^v * E₀
  have hE₁ : 0≤E₁ := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hE₀
  refine ⟨E₁*M,mul_nonneg hE₁ (Nat.cast_nonneg _),?_⟩
  intro φ g u hu q hq s hs hch k₀ hk₀ hg
  let a := siegelTorus (K:=K) s hs
  let S : Set D := (fun t=>a*t) '' C
  have hS : IsCompact S := hC.image (continuous_const.mul continuous_id)
  let B₁ : Set G := iwasawaCoordinates '' ((S×ˢW)×ˢ(univ:Set L))
  have hB₁ : IsCompact B₁ := ((hS.prod hW).prod isCompact_univ).image continuous_iwasawaCoordinates
  have hB₁siegel (x : G) (hx : x∈B₁) : x.val∈siegelSet W V' d := by
    obtain ⟨⟨⟨t,w⟩,k⟩,⟨⟨ht,hw⟩,_⟩,rfl⟩ := hx
    obtain ⟨t₀,ht₀,rfl⟩ := ht
    obtain ⟨q',hq',hq'₁,s',hs',hch',hdiag⟩ := hshell s hs hch t₀ ht₀
    refine ⟨w,hw,q',⟨hq',hq'₁⟩,s',hs',hch',k.val.val⁻¹,
      (adelicCompactGL (r+1) K).inv_mem k.property,?_⟩
    change w.val*ideleDiag (a*t₀).val*k.val.val⁻¹=w.val*ideleDiag q'*siegelDiagonal s'*k.val.val⁻¹
    rw [show ideleDiag (a*t₀).val=ideleDiag q'*siegelDiagonal s' from hdiag]
    simp only [mul_assoc]
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨cut,_,hcut⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun j=>s j.castSucc-s j.succ) Finset.univ_nonempty
  have hcut' : IsMaxGap s cut := fun j=>hcut j (Finset.mem_univ _)
  let b := maximalParabolicBlockFn (r+1) (cut.val+1)
  have hproper : IsProperParabolicBlockFn b := isProperParabolicBlockFn_maximal (by omega) (by omega)
  let A : Set D := {t | a⁻¹*t∈C}
  let R := ENNReal.ofReal (chamberDelta s*E₀*(chamberBeta s^(m+v))⁻¹)
  have hcover : ∀ t∈A,∀ u∈blockRationalDomain b hproper.1,∀ k : L,
      iwasawaCoordinates ((t,u),k)∈B₁ := by
    intro t ht w hw k
    refine ⟨((t,w),k),⟨⟨?_,hWsub cut hw⟩,Set.mem_univ _⟩,rfl⟩
    exact ⟨a⁻¹*t,ht,by simp [mul_assoc]⟩
  have hbound : ∀ (t : D) (k : L),∀ w∈blockRationalDomain b hproper.1,
      let F := cuspKernelSlice T g.val t k.val.val
      ‖unipotentPeriod (Pattern.full (r+1)) F w-radicalPeriodAverage b hproper.1 F w‖ₑ≤
        if t∈A then R else 0 := by
    intro t k w hw F
    have hh := hK u hu q hq s hs hch k₀ hk₀ t k.val.val k.property cut hcut' w hw
    rw [←hg] at hh
    change ‖unipotentPeriod (Pattern.full (r+1)) F w-radicalPeriodAverage b hproper.1 F w‖≤
      (if t∈A then chamberDelta s*E₀*(chamberBeta s^(m+v))⁻¹ else 0) at hh
    rw [←ofReal_norm]
    by_cases ht : t∈A
    · rw [ite_eq_left ht]
      rw [ite_eq_left ht] at hh
      exact ENNReal.ofReal_le_ofReal hh
    · rw [ite_eq_right ht]
      rw [ite_eq_right ht] at hh
      simpa only [ENNReal.ofReal_zero] using ENNReal.ofReal_le_ofReal hh
  have hmain := cuspConvolution_enorm_le_slice μ μD μL hc₀ hc₀t hμ T φ.val.property g b hproper A hB₁ R hcover hbound
  let f (z : normOneAutomorphicQuotient (r+1) K) := ‖descentCusp φ.val z‖ₑ
  have hf : Measurable f := (continuous_descentCusp φ.val).enorm.measurable
  have hmult := hM hB₁ hB₁siegel f hf
  have he : (fun h : G=>f (inverseCoset (rationalNormOneGL (r+1) K).range h)) =
      fun h : G=>‖φ.val.val h.val‖ₑ := by
    funext h
    simp [f]
  rw [he] at hmult
  have hR : R≤ENNReal.ofReal E₁*ENNReal.ofReal ((chamberBeta s^m)⁻¹) := by
    have hβ := chamberBeta_pos s
    rw [←ENNReal.ofReal_mul hE₁]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (Real.exp (2*((r+1:ℕ):ℝ)*max 0 (-c))^v*chamberBeta s^v)*E₀*
          (chamberBeta s^(m+v))⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (chamberDelta_le_beta c s hch) hE₀) (inv_nonneg.mpr (pow_nonneg hβ.le _))
      _ = _ := by
        rw [pow_add]
        unfold E₁
        field_simp [hβ.ne']
  calc
    _ ≤ R*(∫⁻ h in B₁,‖φ.val.val h.val‖ₑ ∂μ) := hmain
    _ ≤ (ENNReal.ofReal E₁*ENNReal.ofReal ((chamberBeta s^m)⁻¹)) *
        ((M:ℝ≥0∞)*∫⁻ z,f z ∂normOneAutomorphicMeasure (r+1) μ) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hE₁,ENNReal.ofReal_natCast];ac_rfl

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
