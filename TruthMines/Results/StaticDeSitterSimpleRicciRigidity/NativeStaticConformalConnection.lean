/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticClosedLine
import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Genuine conformal metric and parallel distinguished line

The rescaled metric is the actual positive intrinsic tensor
r² g, for r the positive cubic root of the simple Weyl eigenvalue.
Its connection is constructed by the native metric adjustment of
the original connection, not supplied as an assumed connection.
The correction is evaluated by the true metric derivative and
the normalized local top eigenline is parallel, including the
two horizons. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- The genuine conformal metric on the original half-space manifold. -/
def staticConformalMetric (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : PseudoRiemannianMetric I3 M where
  form := fun p => (staticWeylScale S hgap p)^2 • S.g.form p
  smooth_form := by
    have hr := staticWeylScale_smooth S hgap
    have h₂ : ContMDiff I3 𝓘(ℝ,ℝ) ∞ (fun p => (staticWeylScale S hgap p)^2) := by
      rw [show (fun p => (staticWeylScale S hgap p)^2) = staticWeylScale S hgap * staticWeylScale S hgap from
        funext fun p => pow_two _]
      exact hr.mul hr
    exact h₂.smul_section S.g.smooth_form
  symmetric := by
    intro p u v
    simp only [smul_apply,smul_eq_mul,S.g.symmetric p u v]
  nondegenerate := by
    intro p u v h
    apply S.g.nondegenerate p
    ext w
    have hw := congrArg (fun L : TangentSpace I3 p →L[ℝ] ℝ => L w) h
    simp only [smul_apply,smul_eq_mul] at hw
    exact mul_left_cancel₀ (pow_ne_zero _ (staticWeylScale_pos S hgap p).ne') hw

theorem staticConformalMetric_pair (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u v : TangentSpace I3 p) :
    (staticConformalMetric S hgap).form p u v = (staticWeylScale S hgap p)^2 * S.g.form p u v := by
  rfl

theorem staticConformalMetric_riemannian (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ManifoldDivergence.IsRiemannian (m:=2) (staticConformalMetric S hgap) := by
  intro p v hv
  rw [staticConformalMetric_pair]
  exact mul_pos (pow_pos (staticWeylScale_pos S hgap p) 2) (S.riemannian p v hv)

/-- The actual metric-compatible torsion-free adjusted connection. -/
def staticConformalCov (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    CovariantDerivative I3 Euc3 (TangentSpace I3 : M → Type _) :=
  (staticConformalMetric S hgap).adjusted S.cov

theorem staticConformalCov_compatible (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    (staticConformalMetric S hgap).Compatible (staticConformalCov S hgap) :=
  (staticConformalMetric S hgap).adjusted_compatible S.cov

theorem staticConformalCov_torsionFree (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : (staticConformalCov S hgap).torsion = 0 :=
  (staticConformalMetric S hgap).adjusted_torsion_free S.cov S.cov_torsionFree

/-- The original connection's derivative of the literal scaled metric.
This is a tensorial identity, using genuine smooth extensions to test it. -/
theorem staticConformal_metricDerivative (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u v w : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    (staticConformalMetric S hgap).metricDerivative S.cov p u v w =
      2*r p*mvfderiv I3 r p w*S.g.form p u v := by
  let r := staticWeylScale S hgap
  let g := S.g
  let G := staticConformalMetric S hgap
  let Y : Fld := extend Euc3 u
  let Z : Fld := extend Euc3 v
  have hY : MDifferentiableAt I3 I3.tangent (T% Y) p := mdifferentiableAt_extend I3 Euc3 u
  have hZ : MDifferentiableAt I3 I3.tangent (T% Z) p := mdifferentiableAt_extend I3 Euc3 v
  have hYu : Y p = u := extend_apply_self Euc3 u
  have hZv : Z p = v := extend_apply_self Euc3 v
  have hQ := G.metricDerivative_apply S.cov p w Y Z hY hZ
  rw [hYu,hZv] at hQ
  change G.metricDerivative S.cov p u v w = _
  rw [hQ]
  unfold PseudoRiemannianMetric.metricDefect
  simp only [sub_apply,ContinuousLinearMap.comp_apply]
  have hPair : G.pairField Y Z = (r*r) * g.pairField Y Z := by
    funext q
    change G.form q (Y q) (Z q) = r q*r q*g.form q (Y q) (Z q)
    rw [staticConformalMetric_pair,pow_two]
  have hr := (staticWeylScale_smooth S hgap p).mdifferentiableAt (by simp)
  have hg := g.pairField_mdifferentiableAt Y Z p hY hZ
  rw [hPair,mvfderiv_mul (hr.mul hr) hg,mvfderiv_mul hr hr]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  have hcompat := S.cov_compatible p Y Z hY hZ w
  change mvfderiv I3 (g.pairField Y Z) p w =
    g.form p (S.cov Y p w) (Z p)+g.form p (S.cov Z p w) (Y p) at hcompat
  rw [hcompat]
  change _ - G.form p (Z p) (S.cov Y p w) - G.form p (Y p) (S.cov Z p w) = _
  rw [staticConformalMetric_pair, staticConformalMetric_pair,
    g.symmetric p (Z p) (S.cov Y p w),g.symmetric p (Y p) (S.cov Z p w)]
  rw [show g.pairField Y Z p = g.form p (Y p) (Z p) from rfl,hYu,hZv]
  change (r p*r p)*(g.form p (S.cov Y p w) v+g.form p (S.cov Z p w) u) +
    g.form p u v * (r p * mvfderiv I3 r p w + r p * mvfderiv I3 r p w) -
    (r p)^2 * g.form p (S.cov Y p w) v -
    (r p)^2 * g.form p (S.cov Z p w) u = _
  ring

private theorem staticConformal_correction (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u v : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    let G := staticConformalMetric S hgap
    MetricAdjustment.correction (G.form p) (G.metricDerivative S.cov p) u v =
      (mvfderiv I3 r p u / r p) • v + (mvfderiv I3 r p v / r p) • u -
        (S.g.form p u v / r p) • riemannianGrad S.g r p := by
  let r := staticWeylScale S hgap
  let G := staticConformalMetric S hgap
  change MetricAdjustment.correction (G.form p) (G.metricDerivative S.cov p) u v = _
  apply G.eq_of_form_eq
  intro w
  rw [MetricAdjustment.correction_lower _ (G.form_isInvertible p)]
  rw [staticConformal_metricDerivative,staticConformal_metricDerivative,staticConformal_metricDerivative]
  rw [staticConformalMetric_pair]
  simp only [map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    riemannianGrad_pair]
  change (1/2:ℝ) * (2*r p*mvfderiv I3 r p u*S.g.form p v w+
    2*r p*mvfderiv I3 r p v*S.g.form p u w-
    2*r p*mvfderiv I3 r p w*S.g.form p u v) = _
  field_simp [(staticWeylScale_pos S hgap p).ne']
  ring

/-- The literal conformal Levi-Civita formula, for the constructed actual
connection. No connection smoothness or formula is assumed. -/
theorem staticConformalCov_eq (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (Y : Fld) (p : M) (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    staticConformalCov S hgap Y p u =
      S.cov Y p u + (mvfderiv I3 r p u/r p) • Y p +
        (mvfderiv I3 r p (Y p)/r p) • u -
        (S.g.form p (Y p) u/r p) • riemannianGrad S.g r p := by
  change S.cov Y p u + MetricAdjustment.correction
    ((staticConformalMetric S hgap).form p)
    ((staticConformalMetric S hgap).metricDerivative S.cov p) (Y p) u = _
  rw [staticConformal_correction]
  abel

section Parallel
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The unnormalized unit top eigenline has just its scalar conformal
connection rate. This holds at the true horizons as well. -/
theorem staticConformalCov_unitLine (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    staticConformalCov S hgap nu p u = (mvfderiv I3 r p u/r p) • nu p := by
  rw [staticConformalCov_eq,staticRepeated_unitLine_covariant S hgap hU nu hn he hp u]
  abel

def staticConformalUnitLine (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) : Fld :=
  (fun p => (staticWeylScale S hgap p)⁻¹) • nu

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticConformalUnitLine_unit (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) (p : M)
    (hn : S.g.form p (nu p) (nu p) = 1) :
    (staticConformalMetric S hgap).form p (staticConformalUnitLine S hgap nu p)
      (staticConformalUnitLine S hgap nu p) = 1 := by
  rw [staticConformalMetric_pair]
  unfold staticConformalUnitLine
  change (staticWeylScale S hgap p)^2 *
    S.g.form p ((staticWeylScale S hgap p)⁻¹ • nu p) ((staticWeylScale S hgap p)⁻¹ • nu p) = 1
  simp only [map_smul,smul_apply,smul_eq_mul,hn,mul_one]
  field_simp [(staticWeylScale_pos S hgap p).ne']

/-- The normalized distinguished eigenline is parallel for the *actual*
conformal connection, on any genuine smooth local unit section. -/
theorem staticConformalUnitLine_parallel (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀ q ∈ U, S.g.form q (nu q) (nu q) = 1 ∧
      ∀ u, staticWeyl3 S q (nu q) u = staticWeylLargest S hgap q * S.g.form q (nu q) u)
    {p : M} (hp : p ∈ U) (u : TangentSpace I3 p) :
    staticConformalCov S hgap (staticConformalUnitLine S hgap nu) p u = 0 := by
  let r := staticWeylScale S hgap
  let f := fun q => (r q)⁻¹
  have hrp : r p ≠ 0 := (staticWeylScale_pos S hgap p).ne'
  have hr : MDifferentiableAt I3 𝓘(ℝ,ℝ) r p :=
    (staticWeylScale_smooth S hgap p).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I3 𝓘(ℝ,ℝ) f p := hr.inv hrp
  have hnu := ((hn p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hprod : r*f = fun _ : M => (1:ℝ) := by
    funext q
    change r q*(r q)⁻¹ = 1
    exact mul_inv_cancel₀ (staticWeylScale_pos S hgap q).ne'
  have hd : mvfderiv I3 f p u = -(mvfderiv I3 r p u)/(r p)^2 := by
    have h : mvfderiv I3 (r*f) p u = 0 := by rw [hprod,mvfderiv_const,zero_apply]
    rw [mvfderiv_mul hr hf] at h
    simp only [add_apply,smul_apply,smul_eq_mul] at h
    change r p * mvfderiv I3 f p u + (r p)⁻¹ * mvfderiv I3 r p u = 0 at h
    apply (eq_div_iff (pow_ne_zero _ hrp)).2
    apply (mul_left_cancel₀ hrp)
    field_simp [hrp] at h ⊢
    nlinarith
  change staticConformalCov S hgap (f • nu) p u = 0
  rw [(staticConformalCov S hgap).isCovariantDerivativeOnUniv.leibniz hnu hf]
  change f p • staticConformalCov S hgap nu p u + mvfderiv I3 f p u • nu p = 0
  rw [staticConformalCov_unitLine S hgap hU nu hn he hp u, hd,smul_smul, ← add_smul]
  change ((r p)⁻¹*(mvfderiv I3 r p u/r p) + -mvfderiv I3 r p u/(r p)^2) • nu p = 0
  have hh : (r p)⁻¹*(mvfderiv I3 r p u/r p) + -mvfderiv I3 r p u/(r p)^2 = 0 := by
    field_simp [hrp]
    ring
  rw [hh,zero_smul]

end Parallel
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
