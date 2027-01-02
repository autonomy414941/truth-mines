/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryKilling
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticKillingPolePeriod
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticNoStrutODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Actual compact horizon no-strut rigidity (BY3 Step 4)

On each genuine compact connected boundary component the reciprocal
scale has the already proved pure-trace Hessian and actual first
integrals. If it is nonconstant, its actual minimum and maximum have
strict opposite angular rates. The actual oriented rotational gradient
has a complete isometric flow on the compact boundary. First-jet
rigidity identifies the two smooth pole periods; the exact cubic
perfect-square identity then rules out distinct extrema. No spherical
topology, polar chart, or model isometry is an entry assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M

/-- The actual first-integral cubic and its derivative at real critical
points in the same boundary component. -/
theorem staticBoundaryReciprocal_pole_cubic
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : H) {q : H} (hq : q ∈ connectedComponent p)
    (he : staticBoundaryReciprocalEnergy S hgap q = 0) :
    let A := staticBoundaryReciprocalFirst S hgap p
    let B := staticBoundaryReciprocalSecond S hgap p
    let u := staticBoundaryReciprocal S hgap q
    let P := staticHorizonPoleCubic S.Λ A (-B)
    P u = 0 ∧ deriv P u / u = 2 * staticBoundaryReciprocalHalfLap S hgap q := by
  let A := staticBoundaryReciprocalFirst S hgap p
  let B := staticBoundaryReciprocalSecond S hgap p
  let u := staticBoundaryReciprocal S hgap q
  let ψ := staticBoundaryReciprocalHalfLap S hgap q
  let P := staticHorizonPoleCubic S.Λ A (-B)
  have hu : 0 < u := staticBoundaryReciprocal_positive S hgap q
  obtain ⟨hA,hB⟩ := staticBoundaryReciprocal_component_integrals S hgap p q hq
  change staticBoundaryReciprocalFirst S hgap q = A at hA
  change staticBoundaryReciprocalEnergy S hgap q -
    2*staticBoundaryReciprocalFirst S hgap q*u+S.Λ/3*u^2+u⁻¹ = B at hB
  rw [he,hA] at hB
  have hmul := congrArg (fun r : ℝ => r*u) hB
  have hinv : u⁻¹*u=1 := inv_mul_cancel₀ hu.ne'
  have hroot : P u=0 := by
    change -(S.Λ/3)*u^3+2*A*u^2-(-B)*u-1=0
    nlinarith only [hmul,hinv]
  refine ⟨hroot,?_⟩
  have hratio : deriv P u/u - (2*A-2*S.Λ/3*u+1/u^2) = P u/u^2 := by
    unfold P
    rw [staticHorizonPoleCubic_deriv]
    unfold staticHorizonPoleCubic
    field_simp [hu.ne']
    ring
  rw [hroot,zero_div] at hratio
  have hh := sub_eq_zero.mp hratio
  rw [hh]
  change ψ+S.Λ/3*u-1/(2*u^2)=A at hA
  change 2*A-2*S.Λ/3*u+1/u^2=2*ψ
  field_simp [hu.ne'] at hA ⊢
  nlinarith only [hA]

/-- The reciprocal scale is constant on each actual connected horizon.
The proof uses the actual intrinsic flow, not assumed pole coordinates. -/
theorem staticBoundaryReciprocal_const_on_component
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p₀ : H) :
    ∀ q ∈ connectedComponent p₀,
      staticBoundaryReciprocal S hgap q = staticBoundaryReciprocal S hgap p₀ := by
  let : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace Euc2 H
  let u := staticBoundaryReciprocal S hgap
  let ψ := staticBoundaryReciprocalHalfLap S hgap
  let g := staticBoundaryMetric S
  let D := staticBoundaryCov S
  let X := staticBoundaryRotationalField S hgap
  let C := connectedComponent p₀
  have hCcompact : IsCompact C := isClosed_connectedComponent.isCompact
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCp : IsPreconnected C := isConnected_connectedComponent.isPreconnected
  have hp₀ : p₀ ∈ C := mem_connectedComponent
  have hu : Continuous u := (staticBoundaryReciprocal_smooth S hgap).continuous
  intro q hq
  change u q = u p₀
  by_contra hne
  obtain ⟨p,hp,hmin⟩ := hCcompact.exists_isMinOn ⟨p₀,hp₀⟩ hu.continuousOn
  obtain ⟨r,hr,hmax⟩ := hCcompact.exists_isMaxOn ⟨p₀,hp₀⟩ hu.continuousOn
  have hlt : u p < u r := by
    by_contra! hn
    have h₁ := hmin hp₀
    have h₂ := hmax hp₀
    have h₃ := hmin hq
    have h₄ := hmax hq
    change u p ≤ u p₀ at h₁
    change u p₀ ≤ u r at h₂
    change u p ≤ u q at h₃
    change u q ≤ u r at h₄
    exact hne (by linarith)
  have hcom : connectedComponent p = C := (connectedComponent_eq hp).symm
  have hr' : r∈connectedComponent p := by rw [hcom]; exact hr
  have hmin' : ∀ x∈connectedComponent p, u p≤u x := by rw [hcom]; exact hmin
  have hmax' : ∀ x∈connectedComponent p, u x≤u r := by rw [hcom]; exact hmax
  obtain ⟨hep,her,hψp,hψr⟩ := staticBoundaryReciprocal_component_extrema_signs
    S hgap hr' hmin' hmax' hlt
  have hXp : X p=0 := (staticBoundaryRotationalField_zero_iff S hgap p).2 hep
  have hXr : X r=0 := (staticBoundaryRotationalField_zero_iff S hgap r).2 her
  let J (x : H) : Euc2 →L[ℝ] Euc2 :=
    (show Euc2 →ₗ[ℝ] Euc2 from staticBoundaryRotation S x).toContinuousLinearMap
  have hJ (x : H) (v : Euc2) : J x (J x v) = -v :=
    staticBoundaryRotation_square S x v
  have hskew (x : H) (v : Euc2) : g.form x (J x v) v = 0 := by
    have h := staticBoundaryRotation_antisymmetric S x v v
    change g.form x (J x v) v = -g.form x v (J x v) at h
    rw [g.symmetric x v (J x v)] at h
    linarith
  have hD (x : H) (v : Euc2) : D X x v = ψ x • J x v :=
    staticBoundaryRotationalField_cov S hgap x v
  have hkill (x : H) (v w : TangentSpace I2 x) :
      g.form x (D X x v) w + g.form x v (D X x w) = 0 := by
    rw [hD,hD]
    have h := staticBoundaryRotation_antisymmetric S x v w
    change g.form x (J x v) w = -g.form x v (J x w) at h
    simp only [map_smul,smul_apply,smul_eq_mul,h]
    ring
  have hX : ContMDiff I2 StaticBoundaryModel.tangent ∞ (T% X) :=
    staticBoundaryRotationalField_smooth S hgap
  let F := fundamental_theorem_on_flows hX
  have hdom : F.domain=univ := maximalFlow_domain_univ X F
  have hpos (x : H) (v : Euc2) (hv : v≠0) : 0 < g.form x v v :=
    staticBoundaryMetric_positive S x v hv
  have hsum : ψ p + ψ r = 0 :=
    equal_signed_pole_rates g D (staticBoundaryCov_compatible S)
      (staticBoundaryCov_torsionFree S) X hX hkill hpos F hdom hCo hCp
      p r hp hr hXp hXr (J p) (J r) (hJ p) (hJ r) (hskew p) (hskew r)
      (ψ p) (ψ r) hψp hψr (hD p) (hD r)
  let A := staticBoundaryReciprocalFirst S hgap p
  let B := staticBoundaryReciprocalSecond S hgap p
  let P := staticHorizonPoleCubic S.Λ A (-B)
  obtain ⟨hrootp,hderp⟩ := staticBoundaryReciprocal_pole_cubic S hgap p
    (q:=p) mem_connectedComponent hep
  obtain ⟨hrootr,hderr⟩ := staticBoundaryReciprocal_pole_cubic S hgap p hr' her
  change P (u p)=0 at hrootp
  change P (u r)=0 at hrootr
  change deriv P (u p)/(u p)=2*ψ p at hderp
  change deriv P (u r)/(u r)=2*ψ r at hderr
  have hpu : 0<u p := staticBoundaryReciprocal_positive S hgap p
  have hru : 0<u r := hpu.trans hlt
  have hpoly := staticHorizon_pole_perfect_square hpu hlt hrootp hrootr
  change deriv P (u p)/(u p)+deriv P (u r)/(u r) =
    ((u p)-(u r))^2/((u p)^2*(u r)^2) at hpoly
  rw [hderp,hderr] at hpoly
  have hpositive : 0 < ((u p)-(u r))^2/((u p)^2*(u r)^2) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))
      (mul_pos (sq_pos_of_pos hpu) (sq_pos_of_pos hru))
  linarith only [hsum,hpoly,hpositive]

/-- Actual Gaussian curvature coefficient is constant on every connected
horizon component, since the positive reciprocal scale is constant. -/
theorem staticBoundaryGaussScale_const_on_component
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
    (p : H) :
    ∀ q∈connectedComponent p,
      staticBoundaryGaussScale S hgap q = staticBoundaryGaussScale S hgap p := by
  intro q hq
  simp only [staticBoundaryGaussScale_reciprocal,
    staticBoundaryReciprocal_const_on_component S hgap p q hq]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
