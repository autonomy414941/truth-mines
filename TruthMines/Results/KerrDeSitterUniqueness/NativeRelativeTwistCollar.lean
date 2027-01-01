/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedRodMaximum

/-! # Actual outer-line controlled relative twist maximum

The true regular normalized twist satisfies an equation with a
strictly positive zeroth-order coefficient. On each axial collar,
the explicit outer-line bound suffices. At the horizons the
smooth weighted current has zero trace because rho=UV vanishes
there. The positive-part maximum principle at that degenerate
weight is already available, so no fictitious positive interior
density at a horizon or a prescribed boundary derivative is
introduced. The outer-line estimate itself remains an explicit
input. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def relativeAxisCollarLower (north:Bool)(δ:ℝ):ℝ:=if north then 0 else Real.pi-δ

def relativeAxisCollarUpper (north:Bool)(δ:ℝ):ℝ:=if north then δ else Real.pi

def relativeAxisCollarOuter (north:Bool)(δ:ℝ):ℝ:=if north then δ else Real.pi-δ

def relativeAxisCollar (north:Bool)(δ:ℝ):Set OrbitPlane:=
  orbitRect 0 Real.pi (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)

private theorem relativeAxisCollar_bounds (north:Bool){δ:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi):
    0≤relativeAxisCollarLower north δ∧relativeAxisCollarUpper north δ≤Real.pi∧
      relativeAxisCollarLower north δ<relativeAxisCollarUpper north δ:=by
  cases north
  · exact ⟨sub_nonneg.mpr hδπ.le,le_rfl,sub_lt_self _ hδ⟩
  · exact ⟨le_rfl,hδπ.le,hδ⟩

private theorem relativeAxisCollar_closed (north:Bool){δ:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi):
    relativeAxisCollar north δ⊆closedOrbitRect2:=by
  obtain ⟨ha,hb,_⟩:=relativeAxisCollar_bounds north hδ hδπ
  intro z hz
  exact ⟨hz.1,⟨ha.trans hz.2.1,hz.2.2.trans hb⟩⟩

private theorem relativeAxisCollar_interior (north:Bool){δ:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi):
    Ioo (0:ℝ) Real.pi×ˢIoo (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)⊆Exterior:=by
  obtain ⟨ha,hb,_⟩:=relativeAxisCollar_bounds north hδ hδπ
  intro z hz
  exact ⟨hz.1,⟨ha.trans_lt hz.2.1,hz.2.2.trans_le hb⟩⟩

private theorem relativeAxisCollar_denom_nonzero (north:Bool){δ y:ℝ}(_hδ:0<δ)(hδπ:δ<Real.pi)
    (hy:y∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)):
    1+relativeAxisSign north*Real.cos y≠0:=by
  cases north
  · have hy':y∈Icc (Real.pi-δ) Real.pi:=by simpa [relativeAxisCollarLower,relativeAxisCollarUpper] using hy
    have H:=Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hy'.2
      (show 0<y by linarith [hy'.1])
    rw [Real.cos_zero] at H
    simp [relativeAxisSign]
    linarith
  · have hy':y∈Icc 0 δ:=by simpa [relativeAxisCollarLower,relativeAxisCollarUpper] using hy
    have H:=Real.cos_lt_cos_of_nonneg_of_le_pi hy'.1 (le_refl Real.pi) (hy'.2.trans_lt hδπ)
    rw [Real.cos_pi] at H
    simp [relativeAxisSign]
    linarith

/-- The explicit outer-line bound on the true twist quotient
controls the whole oriented axial collar. This is conditional on
that bound, not on an unstated interior regularity result. -/
theorem nativeAxisNormalizedTwist_collar_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ B:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (hOuter:∀x∈Icc 0 Real.pi,
      |(T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)/
        (S.V (x,relativeAxisCollarOuter north δ))^2|≤B):
    ∀z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B:=by
  let lo:=relativeAxisCollarLower north δ
  let hi:=relativeAxisCollarUpper north δ
  let D:=orbitRect 0 Real.pi lo hi
  let Ω:=Ioo (0:ℝ) Real.pi×ˢIoo lo hi
  let A:=actualTargetBackground S T
  let w:=A.ρ
  let b:=nativeAxisNormalizedTwist S T north
  let C:=targetRelativeTwistCoefficient S.μ A
  have hLoHi:lo<hi:=(relativeAxisCollar_bounds north hδ hδπ).2.2
  have hClosed:D⊆closedOrbitRect2:=relativeAxisCollar_closed north hδ hδπ
  have hInt:Ω⊆Exterior:=relativeAxisCollar_interior north hδ hδπ
  have ws:ContDiff ℝ ∞ w:=(nativeRegularFields S T).rho_smooth
  have wEq:w=fun z=>S.U z*S.V z:=nativeRegularFields_rho S T
  have wp(z:OrbitPlane)(hz:z∈Ω):0<w z:=by
    rw [wEq]
    exact mul_pos (U_pos S (hInt hz)) (V_pos S (hInt hz))
  have bs(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ ∞ b z:=
    nativeAxisNormalizedTwist_smoothAt S T north (S.quotient_pos z (hClosed hz)).2.ne'
      (relativeAxisCollar_denom_nonzero north hδ hδπ hz.2)
  have hOutY:relativeAxisCollarOuter north δ∈Ioo (0:ℝ) Real.pi:=by
    cases north
    · exact ⟨sub_pos.mpr hδπ,sub_lt_self _ hδ⟩
    · exact ⟨hδ,hδπ⟩
  have hOuterB(x:ℝ)(hx:x∈Icc 0 Real.pi):|b (x,relativeAxisCollarOuter north δ)|≤B:=by
    have hp:(x,relativeAxisCollarOuter north δ)∈closedOrbitRect2:=⟨hx,hOutY.1.le,hOutY.2.le⟩
    change |nativeAxisNormalizedTwist S T north (x,relativeAxisCollarOuter north δ)|≤B
    rw [nativeAxisNormalizedTwist_eq_quotient S T north (S.quotient_pos _ hp).2.ne'
      (Real.sin_pos_of_pos_of_lt_pi hOutY.1 hOutY.2).ne']
    exact hOuter x hx
  have edgeB(x:ℝ)(hx:x∈Icc 0 Real.pi):|b (x,lo)|≤B∧|b (x,hi)|≤B:=by
    cases north
    · constructor
      · exact hOuterB x hx
      · change |nativeAxisNormalizedTwist S T false (x,Real.pi)|≤B
        rw [show nativeAxisNormalizedTwist S T false (x,Real.pi)=0 from nativeAxisNormalizedTwist_axis S T false x,abs_zero]
        exact hB
    · constructor
      · change |nativeAxisNormalizedTwist S T true (x,0)|≤B
        rw [show nativeAxisNormalizedTwist S T true (x,0)=0 from nativeAxisNormalizedTwist_axis S T true x,abs_zero]
        exact hB
      · exact hOuterB x hx
  have rodW(y:ℝ):w (0,y)=0∧w (Real.pi,y)=0:=by
    rw [wEq]
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
  have hpde(z:OrbitPlane)(hz:z∈Ω):conformalDiv S.μ w b z=w z*b z*C z:=
    nativeAxisNormalizedTwist_divergence S T north (hInt hz)
  have bound (positive:Bool):∀z∈D,(if positive then b z else -b z)≤B:=by
    let q:OrbitPlane→ℝ:=if positive then b else fun z=> -b z
    have qr(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ ∞ q z:=by
      unfold q
      split
      · exact bs z hz
      · exact (bs z hz).neg
    have qe(z:OrbitPlane)(hz:|b z|≤B):q z≤B:=by
      unfold q
      split
      · exact (le_abs_self _).trans hz
      · exact (neg_le_abs _).trans hz
    have pq(z:OrbitPlane)(hz:z∈Ω):conformalDiv S.μ w q z=w z*q z*C z:=by
      unfold q
      split
      · exact hpde z hz
      · rw [conformalDiv_scalar_neg,hpde z hz]
        ring
    have Jreg(i:Fin 2)(z:OrbitPlane)(hz:z∈D):ContDiffAt ℝ 1
        (positivePartCurrent S.μ B w q i) z:=
      positive_part_current_smooth (ws.contDiffAt.of_le (by simp)) ((qr z hz).of_le (by simp)) i
    have xzero(y:ℝ)(_hy:y∈Icc lo hi):
        positivePartCurrent S.μ B w q 0 (0,y)=0∧
        positivePartCurrent S.μ B w q 0 (Real.pi,y)=0:=by
      simp [positivePartCurrent,(rodW y).1,(rodW y).2]
    have yzero(x:ℝ)(hx:x∈Icc 0 Real.pi):
        positivePartCurrent S.μ B w q 1 (x,lo)=0∧positivePartCurrent S.μ B w q 1 (x,hi)=0:=by
      have qlo:=qe (x,lo) (edgeB x hx).1
      have qhi:=qe (x,hi) (edgeB x hx).2
      simp [positivePartCurrent,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr qlo),
        expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr qhi)]
    have H:=weighted_positive_part_maximum (μ:=S.μ) hB Real.pi_pos hLoHi
      (w:=w) (q:=q) (C:=C) (fun z hz=>(qr z hz).of_le (by simp))
      (fun z _=>ws.differentiable (by simp) z) wp
      (fun z _=>targetRelativeTwistCoefficient_pos S.μ A S.Λ_pos z) pq Jreg xzero yzero
    intro z hz
    cases positive <;> simpa [q] using H z hz
  intro z hz
  have H:=bound true z hz
  have L:=bound false z hz
  change b z≤B at H
  change -b z≤B at L
  exact abs_le.mpr ⟨by linarith,H⟩

/-- Equation (2.3) in the original physical fields, including
the genuine axis value. The independent bound on the outer line
is the only additional hypothesis. -/
theorem nativeRelativeTwist_collar_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {δ B:ℝ}(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (hOuter:∀x∈Icc 0 Real.pi,
      |(T.Y (x,relativeAxisCollarOuter north δ)-relativeAxisTwistValue T north)/
        (S.V (x,relativeAxisCollarOuter north δ))^2|≤B):
    ∀z∈relativeAxisCollar north δ,|T.Y z-relativeAxisTwistValue T north|≤B*(S.V z)^2:=by
  intro z hz
  have hD:=relativeAxisCollar_closed north hδ hδπ hz
  have H:=nativeAxisNormalizedTwist_collar_bound S T north hδ hδπ hB hOuter z hz
  by_cases hy:z.2∈Ioo 0 Real.pi
  · have hV:0<S.V z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (S.quotient_pos z hD).2
    rw [nativeAxisNormalizedTwist_eq_quotient S T north (S.quotient_pos z hD).2.ne'
      (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne',abs_div,abs_of_nonneg (sq_nonneg (S.V z))] at H
    exact (div_le_iff₀ (pow_pos hV 2)).mp H
  · have hyaxis:z.2=(if north then 0 else Real.pi):=by
      cases north
      · have K:z.2∈Icc (Real.pi-δ) Real.pi:=hz.2
        have hp:0<z.2:=by linarith [K.1]
        by_contra h
        exact hy ⟨hp,lt_of_le_of_ne K.2 h⟩
      · have K:z.2∈Icc 0 δ:=hz.2
        have hp:z.2<Real.pi:=K.2.trans_lt hδπ
        by_contra h
        exact hy ⟨lt_of_le_of_ne K.1 (Ne.symm h),hp⟩
    have hY:T.Y z=relativeAxisTwistValue T north:=by
      rw [show z=(z.1,if north then 0 else Real.pi) from Prod.ext rfl hyaxis]
      cases north <;> simp [relativeAxisTwistValue,relativeAxisSign,T.axisLeft,T.axisRight]
    rw [hY,sub_self,abs_zero]
    positivity

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
