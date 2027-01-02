/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeReflectedJetNorm
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowAffineJet
import Mathlib.Tactic

/-! Physical-to-native derivative scaling, invariance of positive jets
under the actual constant time gauge, and quantitative order-six
compactness under explicit physical derivative and modulus ceilings. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff BigOperators
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

/-- The true linear physical packing, with the longitudinal scale μ. -/
def nativePhysicalPack (μ:ℝ):OrbitPlane→L[ℝ]E₂:=
  μ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (stdBasis 0))+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (stdBasis 1)

theorem nativePhysicalPack_apply (μ:ℝ)(p:OrbitPlane):
    nativePhysicalPack μ p=microscopicEuclidean (μ*p.1,p.2):=by
  ext i
  fin_cases i <;> simp [nativePhysicalPack,microscopicEuclidean,stdBasis]

theorem nativePhysicalPack_norm_le {μ:ℝ}(hμ:0≤μ):‖nativePhysicalPack μ‖≤μ+1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro p
  rw [nativePhysicalPack_apply]
  calc
    _≤|μ*p.1|+|p.2|:=microscopicEuclidean_norm_le _
    _=μ*|p.1|+|p.2|:=by rw [abs_mul,abs_of_nonneg hμ]
    _≤μ*‖p‖+‖p‖:=add_le_add (mul_le_mul_of_nonneg_left
      (show |p.1|≤‖p‖ from le_max_left _ _) hμ) (show |p.2|≤‖p‖ from le_max_right _ _)
    _=_:=by ring

theorem physicalJet_to_orbit_bound (S:Space){f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (k:ℕ)(p:OrbitPlane):
    ‖iteratedFDeriv ℝ k f p‖≤
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖*
        (S.μ+1)^k:=by
  let F:=physicalTargetScalar S f
  let L:=nativePhysicalPack S.μ
  have LF : (F ∘ (L : OrbitPlane→E₂)) = f := by
    funext p
    have H:physicalTargetPoint S (L p)=p:=(physicalTargetPoint_eq_iff S _ _).2 (nativePhysicalPack_apply S.μ p)
    change f (physicalTargetPoint S (L p))=f p
    rw [H]
  have Fs:ContDiff ℝ ∞ F:=fs.comp (physicalTargetPoint_smooth S)
  have H:=L.iteratedFDeriv_comp_right Fs p (i:=k) (by simp)
  rw [LF] at H
  rw [H]
  calc
    _≤‖iteratedFDeriv ℝ k F (L p)‖*∏ _i:Fin k,‖L‖:=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _=‖iteratedFDeriv ℝ k F (L p)‖*‖L‖^k:=by simp
    _≤‖iteratedFDeriv ℝ k F (L p)‖*(S.μ+1)^k:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (nativePhysicalPack_norm_le S.μ_pos.le) _) (norm_nonneg _)
    _=_:=by rw [show L p=microscopicEuclidean (S.μ*p.1,p.2) from nativePhysicalPack_apply S.μ p]

/-- Adding a genuine constant changes no positive-order derivative. -/
theorem positive_iteratedFDeriv_add_const {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {f:E→ℝ}(fs:ContDiff ℝ ∞ f)(c:ℝ){k:ℕ}(hk:0<k)(x:E):
    iteratedFDeriv ℝ k (fun z=>f z+c) x=iteratedFDeriv ℝ k f x:=by
  have e : iteratedFDeriv ℝ k (fun z=>f z+c)=
      iteratedFDeriv ℝ k f+iteratedFDeriv ℝ k (fun _:E=>c):=
    iteratedFDeriv_add (fs.of_le (by simp)) contDiff_const
  rw [iteratedFDeriv_const_of_ne hk.ne'] at e
  simpa using congrFun e x

theorem meanZero_rho_positive_jet (S:Space){k:ℕ}(hk:0<k)(p:OrbitPlane):
    iteratedFDeriv ℝ k (regularRhoLog (meanZeroNormalize S)) p=
      iteratedFDeriv ℝ k (regularRhoLog S) p:=by
  rw [show regularRhoLog (meanZeroNormalize S)=fun p=>regularRhoLog S p+Real.log (meanZeroScale S) from
    funext (rescale_rhoLog S (meanZeroScale_pos S))]
  exact positive_iteratedFDeriv_add_const (regularRhoLog_smooth S) _ hk p

/-- True order-six norm bound from physical jets through order seven.
The positive reciprocal-modulus bounds for compactness are not
inferred here; the upper physical modulus is explicit. -/
theorem meanZeroHolderSix_bound_of_physical_jets (S:Space)(T:GlobalTwist S)
    {M μmax:ℝ}(hM:0≤M)(hμ:S.μ≤μmax)
    (hr:∀p∈closedOrbitRect2,∀k,0<k→k≤7→
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S (regularRhoLog S)) (microscopicEuclidean (S.μ*p.1,p.2))‖≤M)
    (hv:∀p∈closedOrbitRect2,∀k≤7,
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S (regularLogV S)) (microscopicEuclidean (S.μ*p.1,p.2))‖≤M)
    (hs:∀p∈closedOrbitRect2,∀k≤7,
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S S.a) (microscopicEuclidean (S.μ*p.1,p.2))‖≤M)
    (hw:∀p∈closedOrbitRect2,∀k≤7,
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S (nativeRegularFields S T).W) (microscopicEuclidean (S.μ*p.1,p.2))‖≤M):
    ‖meanZeroHolderSix S T‖≤2*((1+Real.pi)*M*(μmax+1)^7):=by
  let B:=M*(μmax+1)^7
  have hμmax:0≤μmax:=S.μ_pos.le.trans hμ
  have hB:0≤B:=by dsimp[B];positivity
  let C:ℝ≥0:=((1+Real.pi)*B).toNNReal
  have hC:(C:ℝ)=(1+Real.pi)*B:=Real.coe_toNNReal _ (by positivity)
  have hBC:B≤C:=by rw [hC];nlinarith [Real.pi_pos,hB]
  have H(f:OrbitPlane→ℝ)(fs:ContDiff ℝ ∞ f)(p:OrbitPlane)(k:ℕ)(hk:k≤7)
      (h:‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖≤M):
      ‖iteratedFDeriv ℝ k f p‖≤B:=by
    calc
      _≤‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖*(S.μ+1)^k:=
        physicalJet_to_orbit_bound S fs k p
      _≤M*(S.μ+1)^k:=mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith only [S.μ_pos]) _)
      _≤M*(μmax+1)^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [S.μ_pos]) (by linarith only [hμ]) _) hM
      _≤B:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hμmax]) hk) hM
  have rB(p:OrbitPlane)(hp:p∈closedOrbitRect2)(k:ℕ)(hk:0<k)(hk7:k≤7):
      ‖iteratedFDeriv ℝ k (regularRhoLog (meanZeroNormalize S)) p‖≤B:=by
    rw [meanZero_rho_positive_jet S hk]
    exact H _ (regularRhoLog_smooth S) p k hk7 (hr p hp k hk hk7)
  have r0(p:OrbitPlane)(hp:p∈closedOrbitRect2):
      |regularRhoLog (meanZeroNormalize S) p|≤B*Real.pi:=
    rectangle_mean_zero_value_bound (regularRhoLog_smooth _) hB (meanZeroNormalize_mean S)
      (fun q hq=>by rw [←norm_iteratedFDeriv_one];exact rB q hq 1 (by decide) (by decide)) p hp
  let F:=nativeRegularFields (meanZeroNormalize S) (meanZeroTwist S T)
  have hW:F.W=(nativeRegularFields S T).W:=regularW_eq_of_twist_eq (meanZeroTwist S T) T rfl rfl
  have hR(k:ℕ)(hk:k≤7)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
      ‖iteratedFDeriv ℝ k F.r p‖≤C:=by
    by_cases h0:k=0
    · subst k
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (r0 p hp).trans (by rw [hC];nlinarith [hB])
    · exact (rB p hp k (Nat.pos_of_ne_zero h0) hk).trans hBC
  have hA(k:ℕ)(hk:k≤7)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
      ‖iteratedFDeriv ℝ k F.a p‖≤C:=
    (H (regularLogV S) (regularLogV_smooth S) p k hk (hv p hp k hk)).trans hBC
  have hS(k:ℕ)(hk:k≤7)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
      ‖iteratedFDeriv ℝ k F.b p‖≤C:=
    (H S.a S.a_smooth p k hk (hs p hp k hk)).trans hBC
  have hW'(k:ℕ)(hk:k≤7)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
      ‖iteratedFDeriv ℝ k F.W p‖≤C:=by
    rw [hW]
    exact (H _ (nativeRegularFields S T).W_smooth p k hk (hw p hp k hk)).trans hBC
  have hα:(1/2:ℝ≥0)≤1:=by rw [←NNReal.coe_le_coe];norm_num
  have hC2:0≤2*(C:ℝ):=by positivity
  have HH:‖meanZeroHolderSix S T‖≤2*(C:ℝ):=by
    apply (pi_norm_le_iff_of_nonneg hC2).2
    intro i
    fin_cases i
    · exact reflectedHolder_norm_le_of_principal_jet_caps 6 hα F.r_smooth F.r_reflected C hR
    · exact reflectedHolder_norm_le_of_principal_jet_caps 6 hα F.a_smooth F.a_reflected C hA
    · exact reflectedHolder_norm_le_of_principal_jet_caps 6 hα F.b_smooth F.b_reflected C hS
    · exact reflectedHolder_norm_le_of_principal_jet_caps 6 hα F.W_smooth F.W_reflected C hW'
  rw [hC] at HH
  simpa only [B,mul_assoc] using HH

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
