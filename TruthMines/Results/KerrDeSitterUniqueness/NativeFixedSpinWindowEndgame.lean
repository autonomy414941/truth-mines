/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeConfluentModelImage
public import TruthMines.Results.KerrDeSitterUniqueness.NativeColdGapUnconditional
import Mathlib.Tactic

/-! # Fixed-spin window endgame

The actual nonmodel minimum horizon lies strictly above the cold
threshold and below the Nariai threshold. This matches the selected
physical model branches, including both signs of the same conserved
charge. Given the literal uniform compactness bounds and genuinely
realized signed model curves, the existing nonmodel area maximum
argument excludes all nonmodels in the actual fixed-spin window.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 350000
open Set Real
open scoped NNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The actual strict universal charge ceiling supplies the strict
physical fixed-spin levels for any nonzero signed charge. -/
theorem actual_fixedSpinAreaLevels_exists (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0):Nonempty (FixedSpinAreaLevels S.Λ T.J):=by
  obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
  have hu:=UltracoldComparison.strict_universal_spin_ceiling S P
  have hEq:P.J=T.J:=(actualSpin_eq S P).symm.trans
    (T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩)
  rw [hEq] at hu
  have hpos:0≤S.Λ*|T.J|:=mul_nonneg S.Λ_pos.le (abs_nonneg _)
  have hright:0≤(1/4:ℝ)*sqrt (2*sqrt 3-3):=by positivity
  have harg:0≤2*sqrt (3:ℝ)-3:=(Real.sqrt_pos.mp (by linarith)).le
  have hsq: (S.Λ*|T.J|)^2<((1/4:ℝ)*sqrt (2*sqrt 3-3))^2:=
    (sq_lt_sq₀ hpos hright).mpr hu
  simp only [mul_pow,sq_abs,Real.sq_sqrt harg] at hsq
  apply fixedSpinAreaLevels_exists S.Λ_pos hJ
  unfold ColdArea.peakSpinSquared
  nlinarith only [hsq]

/-- Changing the sign of the charge does not change the actual cold
area threshold. Both selected physical roots lie in the strictly
monotone branch of the same dimensionless polynomial. -/
theorem fixedSpinAreaLevels_cold_eq_neg {Λ J:ℝ}
    (K:FixedSpinAreaLevels Λ J)(L:FixedSpinAreaLevels Λ (-J)):K.c=L.c:=by
  have he:ColdArea.spinPolynomial (Λ*K.c)=ColdArea.spinPolynomial (Λ*L.c):=by
    rw [K.c_eq,L.c_eq,mul_neg,neg_sq]
  exact mul_left_cancel₀ K.lambdaPos.ne'
    (ColdArea.spinPolynomial_mono.injOn (Ioo_subset_Icc_self K.c_mem)
      (Ioo_subset_Icc_self L.c_mem) he)

/-- In an actual nonmodel, the strict stable-horizon inequality
selects a genuine lower-area cutoff strictly away from the cold
degenerate endpoint, with no analytic premise beyond the locked
smooth spacetime definition. -/
theorem nonmodel_actual_cold_area_gap {Λ J:ℝ}(K:FixedSpinAreaLevels Λ J)
    (S:Space)(T:GlobalTwist S)(hΛ:S.Λ=Λ)(hJ:T.J=J)(hn:¬IsModel S):
    4*Real.pi*K.c<smallerArea S ∧ smallerArea S<4*Real.pi*K.n:=by
  have hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0:=by
    intro H
    apply hn
    obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
    apply model_of_longitudinal_independence S P
    intro p hp
    rw [package_nativeTwist_dx S P T hp]
    exact H p hp
  have hex:∃x:ℝ,minimumHorizon S x:=by
    rcases le_total S.horizonAreaLeft S.horizonAreaRight with h|h
    · exact ⟨0,Or.inl rfl,by rw [min_eq_left h];rfl⟩
    · exact ⟨Real.pi,Or.inr rfl,by rw [min_eq_right h];rfl⟩
  obtain ⟨x,hx⟩:=hex
  have ht:T.J≠0:=by rw [hJ];exact K.spinNe
  obtain ⟨l,u,hl,hu,el,eu,hcold,hhot,ul,uu⟩:=
    nativeNonlongitudinal_minimumHorizon_cold_gap_of_smooth S T hx ht hnot
  have ecl:Λ*K.c=l:=ul _ (Ioo_subset_Icc_self K.c_mem) (by rw [K.c_eq,hΛ,hJ])
  have ecu:Λ*K.n=u:=uu _ (Ioo_subset_Icc_self K.n_mem) (by rw [K.n_eq,hΛ,hJ])
  have hc:K.c<horizonAreaScale S x:=
    lt_of_mul_lt_mul_left (by rw [ecl,←hΛ];exact hcold) K.lambdaPos.le
  have hN:horizonAreaScale S x<K.n:=
    lt_of_mul_lt_mul_left (by rw [ecu,←hΛ];exact hhot) K.lambdaPos.le
  have hA:4*Real.pi*horizonAreaScale S x=smallerArea S:=by
    unfold horizonAreaScale smallerArea
    rw [←hx.2]
    ring
  rw [←hA]
  exact ⟨mul_lt_mul_of_pos_left hc (by positivity),mul_lt_mul_of_pos_left hN (by positivity)⟩

/-- Actual nonmodel window emptiness from the two independently
verified analytic compactness bounds and the actual realized signed
model curves. The curve assumptions supply concrete representatives
and genuine normalized chart values, not an assumed closed locus or
an assumed local openness theorem. -/
theorem nonmodel_window_empty_of_signed_realized_curves
    {Λ J a b C kmin kmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→‖meanZeroHolderSix S T‖≤C)
    (hk:∀ S:Space,fixedSpinWindow Λ J a b S→S.μ⁻¹∈Icc kmin kmax)
    (hcurves:∀ j:ℝ,j=J∨j= -J→
      ∃ (K:FixedSpinAreaLevels Λ j)(B:K.MassBranches)(I:B.SeparationInverse)
        (Φ:ℝ→MeanZeroHolderSpace),
      4*Real.pi*K.c<a ∧ ContinuousOn Φ B.signedDomain ∧
      ∀d∈B.signedDomain,∃ R:Space,∃Q:GlobalTwist R,
        R.Λ=Λ ∧ Q.J=j ∧ I.SignedModelAt d R ∧ EquatorialRegular R Q ∧
        meanZeroHolderChart R Q=Φ d):
    nonmodelAreaSet Λ J a b=∅:=by
  have hM:∀ j:ℝ,j=J∨j= -J→∃ M:Set MeanZeroHolderSpace,IsClosed M∧
      ∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ j a b S→
        (IsModel S↔meanZeroHolderChart S T∈M):=by
    intro j hj
    obtain ⟨K,B,I,Φ,ha,hΦ,hreal⟩:=hcurves j hj
    obtain ⟨d0,hd0,hclosed,_,hiff,_,_⟩:=I.signed_realized_curve_window (b:=b) ha Φ hΦ hreal
    exact ⟨Φ '' Icc (-d0) d0,hclosed.isClosed,hiff⟩
  obtain ⟨K,B,I,Φ,ha,hΦ,hreal⟩:=hcurves J (Or.inl rfl)
  obtain ⟨d0,hd0,_,hanti,hiff,hfind,hall⟩:=I.signed_realized_curve_window (b:=b) ha Φ hΦ hreal
  have hsub:Icc (-d0) d0⊆B.signedDomain:=
    fun _ hd=>⟨(neg_lt_neg hd0.2).trans_le hd.1,hd.2.trans_lt hd0.2⟩
  have hcompact:IsCompact (nonmodelAreaSet Λ J a b):=by
    apply nonmodelAreaSet_isCompact_of_bounds_and_model_curves hΛ hJ hC hkmin hNorm hk
    intro S T hS hm
    obtain ⟨d,hd,he⟩:=hfind S T hS hm
    exact ⟨-d0,d0,d,hd.1,hd.2,Φ,hΦ.mono hsub,hanti,he,hall⟩
  exact nonmodel_window_empty hcompact (fun S _ hn=>nonmodel_smaller_lt_larger S hn)
    (fun S hS hn _=>native_local_smaller_area_step_nonmodel_of_closed_charts hJ hM S hS hn)

end TruthMines.Results.KerrDeSitterUniqueness
end
