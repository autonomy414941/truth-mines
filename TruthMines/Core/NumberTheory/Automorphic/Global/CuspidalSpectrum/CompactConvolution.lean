/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.IntegratedConvolution
import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.TestNeighborhood
public import TruthMines.Core.OperatorTheory.BoundedContinuousHilbertSchmidt

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical ENNReal InnerProductSpace BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
local notation "H" => MonoidHom.range (rationalNormOneGL n K)
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
local notation "ν" => normOneAutomorphicMeasure n μ

/-- Smoothing on the actual closed cusp space is bounded as a map into
bounded continuous functions on the genuine rational quotient. -/
def cuspConvolutionBCF (hn : 0<n) (T : RestrictedGLTest n K) :
    cuspHilbert μ →L[ℂ] (Q→ᵇℂ) := by
  let h := quotientConvolution_rapid μ hn T 0
  let B := Classical.choose h
  have hB := (Classical.choose_spec h).1
  have hbound := (Classical.choose_spec h).2
  have hbd (x : cuspHilbert μ) (q : Q) : ‖quotientConvolution μ T x.val q‖≤B*‖x‖ := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    change _ ≤ (Classical.choose h) * ‖x.val‖
    simpa only [pow_zero,mul_one] using hbound x.val x.property g
  let f (x : cuspHilbert μ) : Q→ᵇℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨quotientConvolution μ T x.val,continuous_quotientConvolution μ T x.val⟩
      (2*B*‖x‖)
      (fun q r=>by
        rw [dist_eq_norm]
        calc
          _≤‖quotientConvolution μ T x.val q‖+
              ‖quotientConvolution μ T x.val r‖ := norm_sub_le _ _
          _≤B*‖x‖+B*‖x‖ := add_le_add (hbd x q) (hbd x r)
          _=_ := by ring)
  let L : cuspHilbert μ→ₗ[ℂ](Q→ᵇℂ) :=
    {toFun:=f
     map_add':=fun x y=>by
       ext q
       exact quotientConvolution_add μ T x.val y.val q
     map_smul':=fun a x=>by
       ext q
       exact quotientConvolution_smul μ T a x.val q}
  exact L.mkContinuous B fun x=> (BoundedContinuousFunction.norm_le (show 0≤B*‖x‖ by positivity)).mpr
    (hbd x)

theorem cuspConvolutionBCF_apply (hn : 0<n) (T : RestrictedGLTest n K)
    (x : cuspHilbert μ) (q : Q) :
    cuspConvolutionBCF μ hn T x q = quotientConvolution μ T x.val q := rfl

/-- Restrict the genuine norm-one right regular action to the closed cusp Hilbert space. -/
def cuspNormOneAction :
    G →* (cuspHilbert μ→L[ℂ]cuspHilbert μ) :=
  closedAction (normOneRightRegular μ) (cuspHilbert μ) (fun g _ hx=>cuspidalHilbert_stable μ g hx)

theorem cuspNormOneAction_val (g : G) (x : cuspHilbert μ) :
    (cuspNormOneAction μ g x).val=normOneRightRegular μ g x.val := rfl

private theorem cuspNormOneAction_continuous (x : cuspHilbert μ) :
    Continuous fun g : G=>cuspNormOneAction μ g x :=
  closedAction_continuous _ _ _ (normOneRightRegular_strongContinuous μ) x

/-- The actual integrated action on the closed cusp space is compact,
from the uniform rapid bound and finite Petersson quotient volume. -/
def compactCuspTest (hn : 0<n) (T : RestrictedGLTest n K) :
    cuspHilbert μ→L[ℂ]cuspHilbert μ :=
  (cuspHilbert μ).toSubmodule.orthogonalProjectionOnto.comp
    ((BoundedContinuousFunction.toLp 2 ν ℂ).comp (cuspConvolutionBCF μ hn T))

theorem isCompactOperator_compactCuspTest (hn : 0<n) (T : RestrictedGLTest n K) :
    IsCompactOperator (compactCuspTest μ hn T) :=
  (TruthMines.Core.OperatorTheory.boundedContinuous_toL2_compact ν
    (cuspConvolutionBCF μ hn T)).clm_comp (cuspHilbert μ).toSubmodule.orthogonalProjectionOnto

private theorem cuspConvolution_toLp_eq (hn : 0<n) (T : RestrictedGLTest n K)
    (x : cuspHilbert μ) :
    (BoundedContinuousFunction.toLp 2 ν ℂ) (cuspConvolutionBCF μ hn T x)=integratedCuspTest μ T x.val := by
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (cuspConvolutionBCF μ hn T x),
    integratedCuspTest_ae μ T x.val] with q hq hq'
  rw [hq,cuspConvolutionBCF_apply]
  exact hq'.symm

/-- The compact test operator is the actual integrated Petersson class. -/
theorem compactCuspTest_val (hn : 0<n) (T : RestrictedGLTest n K) (x : cuspHilbert μ) :
    (compactCuspTest μ hn T x).val=integratedCuspTest μ T x.val := by
  let S := (cuspHilbert μ).toSubmodule
  let F := (BoundedContinuousFunction.toLp 2 ν ℂ) (cuspConvolutionBCF μ hn T x)
  have hF : F=integratedCuspTest μ T x.val := cuspConvolution_toLp_eq μ hn T x
  have hmem : F∈S := hF.symm ▸ integratedCuspTest_mem_cuspHilbert μ T x.val x.property
  calc
    _ = S.starProjection F := rfl
    _ = F := S.starProjection_eq_self_iff.mpr hmem
    _ = _ := hF

/-- The continuous scalar convolution is an actual representative of
the vector returned by compact integrated cusp smoothing. -/
theorem compactCuspTest_ae (hn : 0<n) (T : RestrictedGLTest n K) (x : cuspHilbert μ) :
    (compactCuspTest μ hn T x).val =ᵐ[ν] quotientConvolution μ T x.val := by
  rw [compactCuspTest_val μ hn T x]
  exact integratedCuspTest_ae μ T x.val

theorem integrable_closedCuspTest (T : RestrictedGLTest n K)
    (x : cuspHilbert μ) :
    Integrable (fun g : G=>T.eval g.val • cuspNormOneAction μ g x) μ :=
  ((T.continuous.comp continuous_subtype_val).smul (cuspNormOneAction_continuous μ x)).integrable_of_hasCompactSupport
    (T.hasCompactSupport_normOne_smul (fun g=>cuspNormOneAction μ g x))

set_option maxHeartbeats 1500000 in
/-- Identification with the ordinary Bochner integral of the actual
right regular action; no choice of compact operator enters the theorem. -/
theorem compactCuspTest_apply (hn : 0<n) (T : RestrictedGLTest n K)
    (x : cuspHilbert μ) :
    compactCuspTest μ hn T x=∫ g : G,T.eval g.val • cuspNormOneAction μ g x ∂μ := by
  apply Subtype.ext
  let S := (cuspHilbert μ).toSubmodule
  let : CompleteSpace S := (cuspHilbert μ).isClosed.completeSpace_coe
  have hI := integrable_closedCuspTest μ T x
  have hsub : S.subtypeL (∫ g : G,T.eval g.val • cuspNormOneAction μ g x ∂μ) =
      ∫ g : G,T.eval g.val • normOneRightRegular μ g x.val ∂μ := by
    rw [←S.subtypeL.integral_comp_comm hI]
    apply integral_congr_ae
    filter_upwards [] with g
    rw [map_smul]
    exact congrArg (T.eval g.val • ·) (cuspNormOneAction_val μ g x)
  calc
    (compactCuspTest μ hn T x).val = integratedCuspTest μ T x.val := compactCuspTest_val μ hn T x
    _ = S.subtypeL (∫ g : G,T.eval g.val • cuspNormOneAction μ g x ∂μ) := hsub.symm

set_option maxHeartbeats 900000 in
/-- Any bounded operator intertwining the actual group action commutes
with compact integrated tests, by the Bochner integral identity. -/
theorem compactCuspTest_commute (hn : 0<n) (T : RestrictedGLTest n K)
    (L : cuspHilbert μ→L[ℂ]cuspHilbert μ)
    (hL : ∀ g x,L (cuspNormOneAction μ g x)=cuspNormOneAction μ g (L x)) (x : cuspHilbert μ) :
    L (compactCuspTest μ hn T x)=compactCuspTest μ hn T (L x) := by
  calc
    _ = L (∫ g : G,T.eval g.val • cuspNormOneAction μ g x ∂μ) :=
      congrArg L (compactCuspTest_apply μ hn T x)
    _ = ∫ g : G,L (T.eval g.val • cuspNormOneAction μ g x) ∂μ :=
      (L.integral_comp_comm (integrable_closedCuspTest μ T x)).symm
    _ = ∫ g : G,T.eval g.val • cuspNormOneAction μ g (L x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      rw [map_smul,hL]
    _ = _ := (compactCuspTest_apply μ hn T (L x)).symm

private theorem norm_normalized_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) {c ε : ℝ} (hc : 0<c) (hε : 0<ε) (hb : ‖y-(c:ℂ) • x‖≤c*(ε/2)) :
    ‖((c:ℂ)⁻¹) • y-x‖<ε := by
  have hcC : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hv : ((c:ℂ)⁻¹) • y-x = ((c:ℂ)⁻¹) • (y-(c:ℂ) • x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hcC,one_smul]
  rw [hv,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le]
  calc
    _≤c⁻¹*(c*(ε/2)) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)
    _=ε/2 := by rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    _<ε := by linarith

set_option maxHeartbeats 1000000 in
/-- The genuine restricted compact smooth tests on adelic GL supply
approximate identities after restriction to norm one, in every strongly
continuous bounded representation of that subgroup. -/
theorem exists_restrictedTest_approx_action {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hn : 0<n)
    (σ : G→* (E→L[ℂ]E)) (hcont : ∀ x : E,Continuous fun g=>σ g x)
    (x : E) {ε : ℝ} (hε : 0<ε) :
    ∃ T : RestrictedGLTest n K,∃ c : ℝ,0<c ∧
      (∀ g : AdelicGL n K,∃ a : ℝ,0≤a ∧ T.eval g=(a:ℂ)) ∧
      (∫ g : G,T.eval g.val ∂μ)=(c:ℂ) ∧
      ‖((c:ℂ)⁻¹) • (∫ g : G,T.eval g.val • σ g x ∂μ)-x‖<ε := by
  let V : Set (AdelicGL n K) :=
    {g | ‖σ (normOneProjection hn g) x-x‖<ε/2}
  have hV : V∈𝓝 (1 : AdelicGL n K) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (((hcont x).comp
        (continuous_normOneProjection hn)).sub continuous_const).norm continuous_const
    · change ‖σ (normOneProjection hn 1) x-x‖<ε/2
      rw [map_one,map_one]
      change ‖x-x‖<ε/2
      simpa using half_pos hε
  obtain ⟨T,hT1,hTnn,hTV⟩ := exists_restrictedGLTest_nonneg_nhds hV
  let a : G→ℝ := fun g=>(T.eval g.val).re
  have ha (g : G) : 0≤a g := by
    obtain ⟨b,hb,he⟩ := hTnn g.val
    simpa [a,he] using hb
  have hTa (g : G) : T.eval g.val=(a g:ℂ) := by
    obtain ⟨b,_,he⟩ := hTnn g.val
    simp [a,he]
  have haCont : Continuous a := Complex.continuous_re.comp (T.continuous.comp continuous_subtype_val)
  have haComp0 : HasCompactSupport (fun g : G=>T.eval g.val) := by
    simpa only [smul_eq_mul,mul_one] using T.hasCompactSupport_normOne_smul (fun _=>(1:ℂ))
  have haComp : HasCompactSupport a := haComp0.comp_left Complex.zero_re
  have haInt := haCont.integrable_of_hasCompactSupport (μ:=μ) haComp
  let c := ∫ g,a g ∂μ
  have hc : 0<c := haCont.integral_pos_of_hasCompactSupport_nonneg_nonzero haComp ha (x:=1)
    (by simp [a,hT1])
  have hnorm (g : G) : ‖T.eval g.val‖=a g := by
    rw [hTa,Complex.norm_real,Real.norm_of_nonneg (ha g)]
  have hclose (g : G) : ‖T.eval g.val • (σ g x-x)‖≤a g*(ε/2) := by
    by_cases h0 : T.eval g.val=0
    · simp [a,h0]
    · have hv := hTV h0
      change ‖σ (normOneProjection hn g.val) x-x‖<ε/2 at hv
      rw [normOneProjection_normOne hn g] at hv
      rw [norm_smul,hnorm]
      exact mul_le_mul_of_nonneg_left hv.le (ha g)
  have hI : Integrable (fun g : G=>T.eval g.val • σ g x) μ :=
    ((T.continuous.comp continuous_subtype_val).smul (hcont x)).integrable_of_hasCompactSupport
      (T.hasCompactSupport_normOne_smul (fun g=>σ g x))
  have hTestI : Integrable (fun g : G=>T.eval g.val) μ :=
    (T.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport haComp0
  have hconstI : Integrable (fun g : G=>T.eval g.val • x) μ := hTestI.smul_const x
  have hcInt : (∫ g : G,T.eval g.val ∂μ)=(c:ℂ) := by
    calc
      _ = ∫ g : G,Complex.ofRealCLM (a g) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with g
        exact hTa g
      _ = _ := Complex.ofRealCLM.integral_comp_comm haInt
  have hconst : (∫ g : G,T.eval g.val • x ∂μ)=(c:ℂ) • x := by
    rw [integral_smul_const,hcInt]
  have he : (∫ g : G,T.eval g.val • (σ g x-x) ∂μ)=
      (∫ g : G,T.eval g.val • σ g x ∂μ)-(c:ℂ) • x := by
    calc
      _ = ∫ g : G,(T.eval g.val • σ g x)-(T.eval g.val • x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun g=>smul_sub _ _ _)
      _ = _ := (integral_sub hI hconstI).trans (congrArg₂ Sub.sub rfl hconst)
  have hb := norm_integral_le_of_norm_le (haInt.mul_const (ε/2))
    (Filter.Eventually.of_forall hclose)
  rw [he,integral_mul_const] at hb
  change ‖(∫ g : G,T.eval g.val • σ g x ∂μ)-(c:ℂ) • x‖≤c*(ε/2) at hb
  exact ⟨T,c,hc,hTnn,hcInt,norm_normalized_bound x ((∫ g : G,T.eval g.val • σ g x ∂μ)) hc hε hb⟩

/-- Compact smooth convolution vectors are dense after normalization in the
actual closed cusp Hilbert space. -/
theorem exists_compactCuspTest_approx (hn : 0<n) (x : cuspHilbert μ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ T : RestrictedGLTest n K,∃ c : ℝ,0<c ∧ ‖((c:ℂ)⁻¹) • compactCuspTest μ hn T x-x‖<ε := by
  obtain ⟨T,c,hc,_,_,h⟩ := exists_restrictedTest_approx_action μ hn (cuspNormOneAction μ)
    (cuspNormOneAction_continuous μ) x hε
  refine ⟨T,c,hc,?_⟩
  rw [compactCuspTest_apply μ hn T x]
  exact h

theorem compactCuspTest_separates (hn : 0<n) (x : cuspHilbert μ) (hx : x≠0) :
    ∃ T : RestrictedGLTest n K,compactCuspTest μ hn T x≠0 := by
  obtain ⟨T,c,_,h⟩ := exists_compactCuspTest_approx μ hn x (norm_pos_iff.mpr hx)
  refine ⟨T,fun h0=>?_⟩
  simp [h0] at h

end TruthMines.Core.NumberTheory.Automorphic.Global
end
