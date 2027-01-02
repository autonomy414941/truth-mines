/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowHolderData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualFourthTwistLift
public import TruthMines.Core.Analysis.HolderSpaces.AffinePullback
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
public import TruthMines.Core.Analysis.HolderSpaces.Product
import Mathlib.Tactic

/-! Conversion of local finite-order bounded Hölder estimates to
the actual native regular twist W. The two coefficient functions
have a fixed compact angular range. Smooth compact extensions in
one dimension, the canonical affine contraction pullback, and the
bounded Hölder product give constants independent of centers and
fields. Near a rotation axis the actual fourth-order signed profile
is used, and the sine-ratio denominator is positive even at zero.
Away from both rotation axes the original raw twist is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The compact target coefficient is selected once. In particular
the affine translation of the angular coordinate costs no extra
power of its center in the bounded Hölder norm. -/
private theorem localWindow_affine_coefficients_uniform {m:ℕ}{α:ℝ≥0}(hα:α≤1)
    {K U:Set ℝ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    (a b:ℝ→ℝ)(ha:ContDiffOn ℝ ∞ a U)(hb:ContDiffOn ℝ ∞ b U)
    {N:ℝ}(hN:0≤N):
    ∃D≥0,∀(u w:E₂→ℝ)(i:Fin 2)(d κ r:ℝ),|κ|≤1→
      LocalWindowHolderRep m α u r N→
      (∀x∈closedBall (0:E₂) r,x i+d∈K)→
      (∀x∈closedBall (0:E₂) r,w x=a (x i+d)*u x+κ*b (x i+d))→
      LocalWindowHolderRep m α w r D:=by
  obtain ⟨ae,has,hat,hae⟩:=exists_compact_smooth_extension hK hU hKU
    (fun x hx=>ha.contDiffAt (hU.mem_nhds hx))
  obtain ⟨be,hbs,hbt,hbe⟩:=exists_compact_smooth_extension hK hU hKU
    (fun x hx=>hb.contDiffAt (hU.mem_nhds hx))
  let A:BoundedHolder ℝ ℝ m α:=BoundedHolder.ofFun ae
    (hasBoundedHolder_of_compactSupport hα has hat)
  let B:BoundedHolder ℝ ℝ m α:=BoundedHolder.ofFun be
    (hasBoundedHolder_of_compactSupport hα hbs hbt)
  have hA:(A:ℝ→ℝ)=ae:=BoundedHolder.coe_ofFun _ _
  have hB:(B:ℝ→ℝ)=be:=BoundedHolder.coe_ofFun _ _
  let D:ℝ:=4*2^m*(2*‖A‖)*N+2*‖B‖
  refine ⟨D,by dsimp[D];positivity,?_⟩
  intro u w i d κ r hκ hu hmap heq
  obtain ⟨V,hV,hVN⟩:=hu
  let L:E₂→L[ℝ]ℝ:=EuclideanSpace.proj i
  have hL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x=>by rw [one_mul];exact microscopic_coordinate_abs_le x i)
  let A':BoundedHolder E₂ ℝ m α:=BoundedHolder.affineHolder L d hL hα A
  let B':BoundedHolder E₂ ℝ m α:=BoundedHolder.affineHolder L d hL hα B
  let W:=BoundedHolder.mulHolder hα A' V+κ•B'
  have hA'n:‖A'‖≤2*‖A‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
  have hB'n:‖B'‖≤2*‖B‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
  have hWn:‖W‖≤D:=by
    calc
      _≤‖BoundedHolder.mulHolder hα A' V‖+‖κ•B'‖:=norm_add_le _ _
      _≤4*2^m*‖A'‖*‖V‖+‖B'‖:=by
        apply add_le_add (BoundedHolder.norm_mulHolder_le hα A' V)
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hκ
      _≤D:=add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hA'n (by positivity)) hVN
        (norm_nonneg _) (by positivity)) hB'n
  refine ⟨W,?_,hWn⟩
  intro x hx
  have ha':A' x=a (x i+d):=by
    rw [show A' x=A (x i+d) from BoundedHolder.affineHolder_apply L d hL hα A x,hA]
    exact (hae _ (hmap x hx)).eq_of_nhds
  have hb':B' x=b (x i+d):=by
    rw [show B' x=B (x i+d) from BoundedHolder.affineHolder_apply L d hL hα B x,hB]
    exact (hbe _ (hmap x hx)).eq_of_nhds
  change W x=w x
  rw [show W=BoundedHolder.mulHolder hα A' V+κ•B' from rfl,
    BoundedHolder.add_apply,BoundedHolder.mulHolder_apply,BoundedHolder.smul_apply,smul_eq_mul,
    ha',hb',hV hx,heq x hx]

private theorem signed_sineRatio_positive {x:ℝ}(hx:x∈Ioo (-Real.pi) Real.pi):
    0<sineRatio x:=by
  by_cases h:0≤x
  · exact sineRatio_pos ⟨h,hx.2⟩
  · rw [←sineRatio_even x]
    exact sineRatio_pos ⟨by linarith,by linarith [hx.1]⟩

private theorem coordinate_mem_centered_interval {r:ℝ}{z:E₂}(hz:z∈closedBall 0 r)
    (i:Fin 2):z i∈Icc (-r) r:=abs_le.mp
  ((microscopic_coordinate_abs_le z i).trans (mem_closedBall_zero_iff.mp hz))

private theorem regularTwist_from_fourth (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d:ℝ)(p:OrbitPlane){J:ℝ}(hJ:T.J=J)
    (hp:p.2∈Ioo (-Real.pi) Real.pi):
    (nativeRegularFields S T).W (unitPhysicalChart S i true right north c d p)=
      ((sineRatio p.2)^4)⁻¹*unitPhysicalRegularTwistZ S T i right north c d p+
      relativeAxisSign north*(-(2*J*(Real.cos p.2+2)/positiveAxisTwistDenominator p.2^2)):=by
  have hSine:=pow_ne_zero 4 (signed_sineRatio_positive hp).ne'
  unfold unitPhysicalRegularTwistZ
  rw [hJ,←mul_assoc,inv_mul_cancel₀ hSine,one_mul]
  ring

/-- Actual corner and ordinary axis regular-W estimates at the
same radius as the supplied signed fourth-order twist representative.
The normal is the second coordinate at a corner and the first at an
ordinary axis; the constant is shared by both and by both polar axes. -/
theorem nearPhysical_regularTwist_Holder_of_fourth {m:ℕ}{α:ℝ≥0}(hα:α≤1)
    {J r N:ℝ}(_hr:0<r)(hr:r≤1/4)(hN:0≤N):
    ∃D≥0,∀(S:Space)(T:GlobalTwist S),T.J=J→
      (∀right north:Bool,
        LocalWindowHolderRep m α (cornerPhysicalTwistZ S T right north∘euclideanPlane) r N→
        LocalWindowHolderRep m α ((nativeRegularFields S T).W∘cornerPhysicalOrbit S right north∘euclideanPlane) r D)∧
      (∀(north:Bool)(c:ℝ),
        LocalWindowHolderRep m α (axisPhysicalTwistZ S T north c∘euclideanPlane) r N→
        LocalWindowHolderRep m α ((nativeRegularFields S T).W∘axisPhysicalOrbit S north c∘euclideanPlane) r D):=by
  let K:=Icc (-(1/4:ℝ)) (1/4)
  let U:=Ioo (-Real.pi) Real.pi
  let a:ℝ→ℝ:=fun t=>((sineRatio t)^4)⁻¹
  let b:ℝ→ℝ:=fun t=>-(2*J*(Real.cos t+2)/positiveAxisTwistDenominator t^2)
  have hKU:K⊆U:=fun t ht=>⟨by linarith [ht.1,Real.pi_gt_three],by linarith [ht.2,Real.pi_gt_three]⟩
  have ha:ContDiffOn ℝ ∞ a U:=by
    have H:ContDiffOn ℝ ∞ (fun t:ℝ=>1/(sineRatio t)^4) U:=
      contDiffOn_const.div (sineRatio_smooth.pow 4).contDiffOn
        (fun t ht=>pow_ne_zero _ (signed_sineRatio_positive ht).ne')
    simpa only [one_div] using H
  have hb:ContDiffOn ℝ ∞ b U:=by
    have H:ContDiff ℝ ∞ b:=
      ((contDiff_const.mul (Real.contDiff_cos.add contDiff_const)).div
        (positiveAxisTwistDenominator_smooth.pow 2)
        (fun t=>pow_ne_zero _ (positiveAxisTwistDenominator_pos t).ne')).neg
    exact H.contDiffOn
  obtain ⟨D,hD,HD⟩:=localWindow_affine_coefficients_uniform (m:=m) hα
    (K:=K) (U:=U) isCompact_Icc isOpen_Ioo hKU a b ha hb hN
  have Hcoord(z:E₂)(hz:z∈closedBall 0 r)(i:Fin 2):z i+0∈K:=by
    rw [add_zero]
    exact Icc_subset_Icc (by linarith) hr (coordinate_mem_centered_interval hz i)
  have hsign(north:Bool):|relativeAxisSign north|≤1:=by cases north <;> norm_num [relativeAxisSign]
  refine ⟨D,hD,?_⟩
  intro S T hJ
  constructor
  · intro right north H
    apply HD _ _ 1 0 (relativeAxisSign north) r (hsign north) H (fun x hx=>Hcoord x hx 1)
    intro x hx
    have hp:((euclideanPlane x).2:ℝ)∈U:=hKU (by simpa only [euclideanPlane_apply,add_zero] using Hcoord x hx 1)
    have hChart:unitPhysicalChart S true true right north 0 0 (euclideanPlane x)=cornerPhysicalOrbit S right north (euclideanPlane x):=by
      rw [unitPhysicalChart_coords,cornerPhysicalOrbit_coords];rfl
    have E:=regularTwist_from_fourth S T true right north 0 0 (euclideanPlane x) hJ hp
    rw [hChart] at E
    simpa only [Function.comp_apply,cornerPhysicalTwistZ,a,b,add_zero,euclideanPlane_apply] using E
  · intro north c H
    apply HD _ _ 0 0 (relativeAxisSign north) r (hsign north) H (fun x hx=>Hcoord x hx 0)
    intro x hx
    have hp:(x 0:ℝ)∈U:=hKU (by simpa only [add_zero] using Hcoord x hx 0)
    have hChart:unitPhysicalChart S false true false north c 0 (x 1,x 0)=axisPhysicalOrbit S north c (euclideanPlane x):=by
      rw [unitPhysicalChart_coords,axisPhysicalOrbit_coords];rfl
    have E:=regularTwist_from_fourth S T false false north c 0 (x 1,x 0) hJ hp
    rw [hChart] at E
    simpa only [Function.comp_apply,axisPhysicalTwistZ,a,b,add_zero,euclideanPlane_apply] using E

/-- Away from both axes the same compact-coefficient argument
applies to the actual raw twist. The chart itself is left general
only in its horizontal coordinate: the real angular coordinate
is explicitly d+z_i. This covers the literal signed horizon chart
and the normal-first interior chart without changing either field. -/
theorem awayPhysical_regularTwist_Holder_of_raw {m:ℕ}{α:ℝ≥0}(hα:α≤1)
    {J δ r N:ℝ}(_hδ:0<δ)(_hδπ:δ<Real.pi/2)(_hr:0<r)(hr:r≤δ/2)(hN:0≤N):
    ∃D≥0,∀(S:Space)(T:GlobalTwist S),T.J=J→∀(A:E₂→OrbitPlane)(i:Fin 2)(d:ℝ),
      d∈Icc δ (Real.pi-δ)→
      (∀z∈closedBall 0 r,(A z).2=d+z i)→
      LocalWindowHolderRep m α (T.Y∘A) r N→
      LocalWindowHolderRep m α ((nativeRegularFields S T).W∘A) r D:=by
  let K:=Icc (δ/2) (Real.pi-δ/2)
  let U:=Ioo 0 Real.pi
  let a:ℝ→ℝ:=fun t=>((Real.sin t)^4)⁻¹
  let b:ℝ→ℝ:=fun t=>-(referenceTwist J (0,t)/(Real.sin t)^4)
  have hKU:K⊆U:=fun t ht=>⟨by linarith [_hδ,ht.1],by linarith [_hδ,ht.2]⟩
  have hden(t:ℝ)(ht:t∈U):(Real.sin t)^4≠0:=
    pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have ha:ContDiffOn ℝ ∞ a U:=by
    have H:ContDiffOn ℝ ∞ (fun t:ℝ=>1/(Real.sin t)^4) U:=
      contDiffOn_const.div (Real.contDiff_sin.pow 4).contDiffOn hden
    simpa only [one_div] using H
  have hb:ContDiffOn ℝ ∞ b U:=
    (((referenceTwist_smooth J).comp (contDiff_const.prodMk contDiff_id)).contDiffOn.div
      (Real.contDiff_sin.pow 4).contDiffOn hden).neg
  obtain ⟨D,hD,HD⟩:=localWindow_affine_coefficients_uniform (m:=m) hα
    (K:=K) (U:=U) isCompact_Icc isOpen_Ioo hKU a b ha hb hN
  refine ⟨D,hD,?_⟩
  intro S T hJ A i d hd hA H
  have hmap(z:E₂)(hz:z∈closedBall 0 r):z i+d∈K:=by
    have h:=coordinate_mem_centered_interval hz i
    exact ⟨by linarith [hd.1,h.1],by linarith [hd.2,h.2]⟩
  apply HD _ _ i d 1 r (by norm_num) H hmap
  intro z hz
  have he:=congrFun (nativeRegularFields_twist S T) (A z)
  change referenceTwist T.J (A z)+(Real.sin (A z).2)^4*(nativeRegularFields S T).W (A z)=T.Y (A z) at he
  have hE:(A z).2=z i+d:=by rw [hA z hz,add_comm]
  have hRef:referenceTwist J (A z)=referenceTwist J (0,z i+d):=by unfold referenceTwist;rw [hE]
  rw [hJ,hE,hRef] at he
  change (nativeRegularFields S T).W (A z)=
    ((Real.sin (z i+d))^4)⁻¹*T.Y (A z)+1*(-(referenceTwist J (0,z i+d)/(Real.sin (z i+d))^4))
  have H0:=hden _ (hKU (hmap z hz))
  have hW:(nativeRegularFields S T).W (A z)=
      (T.Y (A z)-referenceTwist J (0,z i+d))/(Real.sin (z i+d))^4:=by
    apply (eq_div_iff H0).2
    linear_combination he
  rw [hW];ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
