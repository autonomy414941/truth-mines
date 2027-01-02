/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTiltConservation
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTiltConservation

/-! # The actual local normal-line lapse acceleration

The static lapse Hessian and the closed repeated-line identities give
the derivative of the normal lapse rate, including at the horizon.
No division by the lapse, curve completeness or tilt-zero assumption
is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

def staticUnitLineLapseRate (S : CompactOrientedStaticDeSitterTriple M) (nu : Fld) : M → ℝ :=
  fun p => mvfderiv I3 S.V p (nu p)

theorem staticUnitLineLapseRate_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (nu : Fld)
    (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (staticUnitLineLapseRate S nu) U :=
  fun p hp => (staticScalarRate_smoothAt S.V nu (S.V_smooth p)
    ((hn p hp).contMDiffAt (hU.mem_nhds hp))).contMDiffWithinAt

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The normal lapse rate has genuine strictly negative derivative
where the lapse is positive; this exact equation also extends to the
actual closed horizon. The tilt is the native nonnegative quantity. -/
theorem staticUnitLineLapseRate_derivative (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q)=1 ∧
      ∀ v, staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p∈U) :
    mvfderiv I3 (staticUnitLineLapseRate S nu) p (nu p)=
      -S.V p*((staticWeylScale S hgap p)^3+S.Λ/3+staticTilt S hgap nu p) := by
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g S.V
  let R := riemannianGrad S.g r
  let P := staticTransverseProjection S p (nu p) (R p)
  let Q := staticTransverseProjection S p (nu p) (B p)
  have hr : r p≠0 := (staticWeylScale_pos S hgap p).ne'
  have hnu := ((hn p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := (S.gradV_smooth p).mdifferentiableAt (by simp)
  have hA : staticUnitLineLapseRate S nu=S.g.pairField B nu :=
    funext fun q => (staticGrad_pair S q (nu q)).symm
  have h := S.cov_compatible p B nu hB hnu (nu p)
  change mvfderiv I3 (S.g.pairField B nu) p (nu p) =
    S.g.form p (S.cov B p (nu p)) (nu p)+
    S.g.form p (S.cov nu p (nu p)) (B p) at h
  have ht := staticTop_lapse_hessian S hgap p (nu p) (he p hp).2
  rw [← staticWeylScale_cube S hgap p] at ht
  change S.cov B p (nu p)=(-S.V p*((r p)^3+S.Λ/3)) • nu p at ht
  have hacc := staticRepeated_unitLine_covariant S hgap hU nu hn he hp (nu p)
  change S.cov nu p (nu p)=(S.g.form p (nu p) (nu p)/r p) • R p -
    (mvfderiv I3 r p (nu p)/r p) • nu p at hacc
  rw [(he p hp).1,← riemannianGrad_pair,S.g.symmetric p (R p) (nu p)] at hacc
  have hacc' : S.cov nu p (nu p)=(r p)⁻¹ • P := by
    rw [hacc,show P=R p-S.g.form p (nu p) (R p) • nu p from rfl,
      smul_sub,smul_smul,one_div,div_eq_mul_inv,mul_comm (r p)⁻¹]
  have hprod := staticTilt_projected_product S hgap hU nu hn he hp
  change S.V p • P=-(r p) • Q at hprod
  have horth : S.g.form p (nu p) P=0 :=
    staticTransverseProjection_orthogonal S p (nu p) (R p) (he p hp).1
  have hQ : S.g.form p Q P=S.g.form p (B p) P := by
    change S.g.form p (B p-S.g.form p (nu p) (B p) • nu p) P=_
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,horth,mul_zero,sub_zero]
  have hpair := congrArg (fun x => S.g.form p x P) hprod
  simp only [map_smul,smul_apply,smul_eq_mul,hQ] at hpair
  have hBacc : S.g.form p (S.cov nu p (nu p)) (B p) =
      -S.V p*staticTilt S hgap nu p := by
    rw [hacc',map_smul,smul_apply,smul_eq_mul,S.g.symmetric p P (B p)]
    change (r p)⁻¹*S.g.form p (B p) P= -S.V p*(S.g.form p P P/(r p)^2)
    field_simp [hr]
    linarith only [hpair]
  rw [hA,h,ht,hBacc]
  simp only [map_smul,smul_apply,smul_eq_mul,(he p hp).1,mul_one]
  ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
