/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicVacuumWaveEntry
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularCurvature
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameVacuumWave
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarDivergence

/-!
# Actual scalar wave of the mixed frame Riemann components

The vacuum Penrose identity is reused on the genuine Euclidean
coordinate realization of the normal chart. The linear norm
equivalence preserves every coordinate derivative and the literal
moving-frame connection. Hence the component scalar wave and all
five lower-order connection terms transfer without changing the
metric, the frame, or the curvature tensor.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

def affineTensorWaveError (g B:MetricField) (t:E→IKTensor5 3) (z:E)
    (a b k:I) (j:Fin 3→I) : ℝ :=
  let C:=fun a=>directionalMovingConnection g B a
  let DT:=fun a k j=>cylDirection (frameColumn B a) (fun y=>t y k j) z
  frameSlotAction5 (matrixDirection (frameColumn B a) (C b) z) (t z) k j+
  frameSlotAction5 (C b z) (DT a) k j+
  frameSlotAction5 (C a z) (DT b) k j+
  frameSlotAction5 (C a z) (frameSlotAction5 (C b z) (t z)) k j-
    ∑ s:I,C a z s b*frameSlotAction5 (C s z) (t z) k j

lemma euclideanDerivative_local_transfer {U:Set E} (hU:IsOpen U)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U)
    {fe:Vec5→ℝ} (he:∀ x:Vec5,euclideanCoordinates5 x∈U→fe x=f (euclideanCoordinates5 x))
    {x:Vec5} (hx:euclideanCoordinates5 x∈U) (i:I) :
    pderiv5 i fe x=D i f (euclideanCoordinates5 x) := by
  have hEq:fe=ᶠ[𝓝 x] f∘euclideanCoordinates5:=by
    filter_upwards [(hU.preimage euclideanCoordinates5.continuous).mem_nhds hx] with y hy
    exact he y hy
  unfold pderiv5 Coordinate.partialAlong
  rw [hEq.fderiv_eq]
  exact pderiv5_comp_euclideanCoordinates5
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i

lemma affineFrame_directional_transfer {U:Set E} (hU:IsOpen U)
    (B:MetricField) {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U)
    {fe:Vec5→ℝ} (he:∀ x:Vec5,euclideanCoordinates5 x∈U→fe x=f (euclideanCoordinates5 x))
    {x:Vec5} (hx:euclideanCoordinates5 x∈U) (i:I) :
    frameDirectional5 (B∘euclideanCoordinates5) fe x i=
      cylDirection (frameColumn B i) f (euclideanCoordinates5 x) := by
  unfold frameDirectional5 cylDirection frameColumn
  exact Finset.sum_congr rfl fun a _=>by
    rw [euclideanDerivative_local_transfer hU hf he hx a]
    rfl

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma euclideanRiemann_eq_affine {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {x:Vec5} (hx:x∈c.euclideanDomain) :
    nativeRiemannTensor5 (c.euclideanMetric g) x=c.affineRiemann g (euclideanCoordinates5 x) := by
  funext k j
  unfold nativeRiemannTensor5 riemann5 affineRiemann Coordinate.riemann
  simp_rw [c.euclideanConnection_partial hg hx,c.euclideanConnection_eq hg hx]

lemma euclideanMovingConnection_transfer {Ω:ℝ} {g B:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {U:Set E} (hU:IsOpen U) (hsub:U⊆c.spacetimeDomain)
    (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) U)
    {x:Vec5} (hx:euclideanCoordinates5 x∈U) (i:I) :
    movingFrameConnection5 (c.euclideanMetric g) (B∘euclideanCoordinates5) x i=
      directionalMovingConnection (c.metric g) B i (euclideanCoordinates5 x) := by
  let y:=euclideanCoordinates5 x
  have hD(l p q:I):pderiv5 l (fun y=>(B∘euclideanCoordinates5) y p q) x=
      D l (fun y=>B y p q) y :=
    pderiv5_comp_euclideanCoordinates5
      (((hB p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) l
  have hCov(l:I):nativeFrameCovDeriv5 (c.euclideanMetric g) (B∘euclideanCoordinates5) x l=
      matrixPartial l B y+coordinateLCMatrix (c.metric g) l y*B y := by
    ext p q
    change pderiv5 l (fun y=>(B∘euclideanCoordinates5) y p q) x+
      (∑ s:I,christoffel5 (c.euclideanMetric g) x p l s*(B y) s q)=
      D l (fun z=>B z p q) y+
        ∑ s:I,coordinateLCMatrix (c.metric g) l y p s*(B y) s q
    rw [hD]
    congr 1
    exact Finset.sum_congr rfl fun s _=>by rw [c.euclideanConnection_eq hg (hsub hx)];rfl
  ext a b
  rw [movingFrameConnection_coord5]
  change (∑ l:I,B y l i*movingCoordinateConnection5 (c.euclideanMetric g)
    (B∘euclideanCoordinates5) x l a b)=
      ∑ l:I,B y l i*coordinateMovingConnection (coordinateLCMatrix (c.metric g)) B l y a b
  refine Finset.sum_congr rfl fun l _=>?_
  unfold movingCoordinateConnection5 coordinateMovingConnection
  rw [hCov]
  rfl

/-- The affine scalar wave is obtained directly from the existing
actual Euclidean moving-frame vacuum equation. -/
theorem affineFrameRiemann_scalar_wave {Ω:ℝ} {g B:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {U:Set E} (hU:IsOpen U) (hsub:U⊆c.spacetimeDomain)
    (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) U) (hdB:∀ z∈U,(B z).det≠0)
    {t:E→IKTensor5 3} (ht:∀ k j,ContDiffOn ℝ ∞ (fun z=>t z k j) U)
    (hT:∀ z∈U,t z=c.affineFrameRiemann g (B z) z) {z:E} (hz:z∈U)
    (i:I) (j:Fin 3→I) :
    coordinateScalarWave (c.metric g) (fun y=>t y i j) z=
      frameVacuumPenrose (movingGram (c.metric g) B z)⁻¹ (t z) i j-
        ∑ a:I,∑ b:I,(movingGram (c.metric g) B z)⁻¹ a b*
          affineTensorWaveError (c.metric g) B t z a b i j := by
  let x:=euclideanCoordinates5.symm z
  let V:=euclideanCoordinates5 ⁻¹' U
  let G:=c.euclideanMetric g
  let F:=B∘euclideanCoordinates5
  let te:=fun y=>frameTensor (F y) (nativeRiemannTensor5 G y)
  have hV:IsOpen V:=hU.preimage euclideanCoordinates5.continuous
  have hx:x∈V:=by change euclideanCoordinates5 x∈U;simpa [x] using hz
  have hvac0:=c.euclideanMetric_satisfiesVacuum hg
  have hmaps:V⊆c.euclideanDomain:=fun _ hy=>hsub hy
  have hvac:SatisfiesEinsteinVacuum5 G V :=
    ⟨hV,fun a b=>(hvac0.smooth a b).mono hmaps,
      fun y hy=>hvac0.lorentzian y (hmaps hy),fun y hy=>hvac0.ricci_zero y (hmaps hy)⟩
  have hF(a b:I):ContDiffOn ℝ ∞ (fun y=>F y a b) V:=
    (hB a b).comp euclideanCoordinates5.contDiff.contDiffOn fun _ hy=>hy
  have hdF:∀ y∈V,(F y).det≠0:=fun y hy=>hdB _ hy
  have hte(y:Vec5)(hy:y∈V):te y=t (euclideanCoordinates5 y) := by
    rw [hT _ hy]
    unfold te affineFrameRiemann F
    rw [c.euclideanRiemann_eq_affine hg (hmaps hy)]
    rfl
  let C:=directionalMovingConnection (c.metric g) B
  let Ce:=movingFrameConnection5 G F
  have hCe(y:Vec5)(hy:y∈V)(a:I):Ce y a=C a (euclideanCoordinates5 y):=
    c.euclideanMovingConnection_transfer hg hU hsub hB hy a
  have hC (a k l:I):ContDiffOn ℝ ∞ (fun y=>C a y k l) U := by
    have hΓ (a b c1:I):ContDiffOn ℝ ∞ (fun y=>coordinateLCMatrix (c.metric g) a y b c1) U :=
      (c.connection_smooth hg b a c1).mono hsub
    have hC' := coordinateMovingConnection_smooth hU hΓ hB hdB
    unfold C directionalMovingConnection connectionAlong frameColumn
    exact ContDiffOn.sum fun b _=>(hB b a).mul (hC' b k l)
  have hCeS (a k l:I):ContDiffOn ℝ ∞ (fun y=>Ce y a k l) V := by
    refine ((hC a k l).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ hy=>hy)).congr ?_
    intro y hy;rw [hCe y hy];rfl
  have hteS(k:I)(l:Fin 3→I):ContDiffOn ℝ ∞ (fun y=>te y k l) V := by
    refine ((ht k l).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ hy=>hy)).congr ?_
    intro y hy;rw [hte y hy];rfl
  have hW:=componentScalarWave_curvature hvac hF hdF hCeS hteS hx i j
  change componentScalarWave G F (fun y=>te y i j) x=
    frameVacuumPenrose (nativeFrameMetric5 G F x)⁻¹ (te x) i j-
      ∑ a:I,∑ b:I,(nativeFrameMetric5 G F x)⁻¹ a b*frameTensorWaveError5 G F te x a b i j at hW
  have hmetric:nativeFrameMetric5 G F x=movingGram (c.metric g) B z:=by
    simp only [nativeFrameMetric5,movingGram,G,F,Function.comp_apply,euclideanMetric,x,
      ContinuousLinearEquiv.apply_symm_apply]
  have htx:te x=t z:=by rw [hte x hx];simp [x]
  have hCeq(a:I):Ce x a=C a z:=by rw [hCe x hx];simp [x]
  have hDT (a k:I)(l:Fin 3→I):
      frameDirectional5 F (fun y=>te y k l) x a=
      cylDirection (frameColumn B a) (fun y=>t y k l) z := by
    have h:=affineFrame_directional_transfer hU B (ht k l)
      (fun y hy=>congrFun (congrFun (hte y hy) k) l) hx a
    simpa only [x,ContinuousLinearEquiv.apply_symm_apply] using h
  have hDC (a b k l:I):
      frameDirectional5 F (fun y=>Ce y b k l) x a=
      matrixDirection (frameColumn B a) (C b) z k l := by
    have h:=affineFrame_directional_transfer hU B (hC b k l)
      (fun y hy=>congrFun (congrFun (hCe y hy b) k) l) hx a
    simpa only [x,ContinuousLinearEquiv.apply_symm_apply,matrixDirection] using h
  have hErr(a b:I):frameTensorWaveError5 G F te x a b i j=
      affineTensorWaveError (c.metric g) B t z a b i j := by
    have hA:frameConnectionDirectional5 G F x a b=matrixDirection (frameColumn B a) (C b) z := by
      ext k l
      exact hDC a b k l
    have hE(s:I):frameDirectionalTensor5 F te x s=
        fun k l=>cylDirection (frameColumn B s) (fun y=>t y k l) z :=
      funext fun k=>funext fun l=>hDT s k l
    unfold frameTensorWaveError5 affineTensorWaveError
    dsimp only
    have hCc(s:I):movingFrameConnection5 G F x s=directionalMovingConnection (c.metric g) B s z:=hCeq s
    rw [hA,htx,hCc b,hCc a,hE a,hE b]
    congr 1
    exact Finset.sum_congr rfl fun s _=>by rw [hCc s]
  have hScalar:componentScalarWave G F (fun y=>te y i j) x=
      coordinateScalarWave (c.metric g) (fun y=>t y i j) z := by
    let ff:E→ℝ:=fun y=>t y i j
    let H:Matrix I I ℝ:=fun a b=>D a (D b ff) z-
      ∑ k:I,coordinateLCMatrix (c.metric g) a z k b*D k ff z
    have hdf(b:I):ContDiffOn ℝ ∞ (D b ff) U:=D_smooth hU (ht i j) b
    have h1(y:Vec5)(hy:y∈V)(b:I):pderiv5 b (fun y=>te y i j) y=D b ff (euclideanCoordinates5 y) :=
      euclideanDerivative_local_transfer hU (ht i j) (fun y hy=>congrFun (congrFun (hte y hy) i) j) hy b
    have h2(a b:I):pderiv5 a (pderiv5 b (fun y=>te y i j)) x=D a (D b ff) z := by
      have h:=euclideanDerivative_local_transfer hU (hdf b) (fun y hy=>h1 y hy b) hx a
      simpa only [x,ContinuousLinearEquiv.apply_symm_apply] using h
    have h1x(b:I):pderiv5 b (fun y=>te y i j) x=D b ff z:=by rw [h1 x hx];simp [x]
    have hH(p q:I):pderiv5 p (pderiv5 q (fun y=>te y i j)) x-
        (∑ k:I,christoffel5 G x k p q*pderiv5 k (fun y=>te y i j) x)=H p q := by
      rw [h2]
      congr 1
      refine Finset.sum_congr rfl fun k _=>?_
      rw [h1x]
      change christoffel5 (c.euclideanMetric g) x k p q*D k ff z=_
      rw [c.euclideanConnection_eq hg (hmaps hx)]
      simp only [x,ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hFz:F x=B z:=by simp [F,x]
    let N:Matrix I I ℝ:=(nativeFrameMetric5 G F x)⁻¹
    calc
      _ = ∑ a:I,∑ b:I,N a b*(∑ p:I,∑ q:I,B z p a*B z q b*H p q) := by
        unfold componentScalarWave
        change (∑ a:I,∑ b:I,N a b*_) = _
        refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
        congr 1
        rw [nativeMovingScalarHessian5 hV G hF hdF (hteS i j) hx,hFz]
        exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>by rw [hH]
      _ = _ := by
        rw [frame_contraction5]
        rw [show B z*N*(B z)ᵀ=(c.metric g z)⁻¹ by
          unfold N
          rw [hmetric]
          exact nativeFrameInverse_congruence5 _ _ (c.metric_det_ne_zero hg (hsub hz)) (hdB z hz)]
        rfl
  rw [hScalar,hmetric,htx] at hW
  simpa only [hErr] using hW

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
