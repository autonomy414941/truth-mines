/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedPoleSmoothProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedTransverseArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! The transverse area-coordinate composition of an actual spatial
product chart. The spatial map and its genuine product coefficients
are explicit inputs; only the meridian coordinate is changed here.
The resulting pulled-back metric is diagonal and nondegenerate on
the open principal product, and each point has a true smooth local
inverse. No entire spatial coordinate or field equation is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Function Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The literal transverse coordinate switch, with the already
selected spatial coordinate left unchanged. -/
def transverseSplitArgument (p:OrbitPlane):OrbitPlane :=
  (transverseAreaInverse p.1,p.2)

def transverseSplitMap (Φ:OrbitPlane→OrbitPlane):OrbitPlane→OrbitPlane:=
  Φ∘transverseSplitArgument

def transverseCoordinateProj (i:OrbitSlot):OrbitPlane→L[ℝ]ℝ:=
  if i=0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

theorem transverseCoordinate_frame (v:OrbitPlane):
    v=∑ i:OrbitSlot,transverseCoordinateProj i v • planarBasis i:=by
  apply Prod.ext <;> simp [Fin.sum_univ_two,transverseCoordinateProj,planarBasis]

theorem transverseSplitArgument_smoothAt {p:OrbitPlane}(hp:p.1∈Ioo (-1:ℝ) 1):
    ContDiffAt ℝ ∞ transverseSplitArgument p:=
  ((transverseAreaInverse_smoothAt hp).comp p contDiffAt_fst).prodMk contDiffAt_snd

/-- The actual derivative in the meridian direction is nonzero and
the second coordinate is unchanged. -/
theorem transverseSplitArgument_fderiv_bijective {p:OrbitPlane}(hp:p.1∈Ioo (-1:ℝ) 1):
    Function.Bijective (fderiv ℝ transverseSplitArgument p):=by
  let d:=deriv transverseAreaInverse p.1
  have dn:d≠0:=by
    intro h
    have E:=transverseAreaInverse_derivative_product hp
    change Real.pi*Real.sin (Real.pi*transverseAreaInverse p.1)*d=1 at E
    rw [h,mul_zero] at E
    norm_num at E
  have hs:=transverseAreaInverse_smoothAt hp
  have D₁:=((hs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  have D₂:HasFDerivAt (fun q:OrbitPlane=>q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have D:∀v:OrbitPlane,fderiv ℝ transverseSplitArgument p v=(d*v.1,v.2):=by
    intro v
    rw [show fderiv ℝ transverseSplitArgument p=_ from (D₁.prodMk D₂).fderiv]
    apply Prod.ext
    · simp [d,ContinuousLinearMap.comp_apply]
      ring
    · rfl
  constructor
  · intro x y h
    rw [D,D] at h
    have hf:d*x.1=d*y.1:=congrArg Prod.fst h
    have hs:=congrArg (fun w:OrbitPlane=>w.2) h
    exact Prod.ext (mul_left_cancel₀ dn hf) hs
  · intro y
    refine ⟨(y.1/d,y.2),?_⟩
    rw [D]
    apply Prod.ext
    · change d*(y.1/d)=y.1
      field_simp [dn]
    · rfl

/-- The plain coordinate matrix pullback is exactly the native
bilinear physical metric on the two actual coordinate derivatives. -/
theorem transverseCoordinate_pullback_entry (a:OrbitPlane→ℝ)(Ψ:OrbitPlane→OrbitPlane)
    (p:OrbitPlane)(i j:OrbitSlot):
    let J:=Coordinate.jacobian planarBasis transverseCoordinateProj Ψ p
    (J.transpose*conformalBase 1 a (Ψ p)*J) i j=
      conformalAreaPair 1 a (Ψ p) (planeD i Ψ p) (planeD j Ψ p):=by
  intro J
  rw [Coordinate.pullback_entry]
  simp [J,Coordinate.jacobian,Coordinate.partialAlong,transverseCoordinateProj,
    conformalBase,Ernst.CircularNative.sym2,Fin.sum_univ_two,planeD,orbitD,conformalAreaPair,
    flatAreaPair_apply]
  ring

namespace ActualTranslatedCylinderMinimumMeridian
variable {η Λ J a0 A δ:ℝ}(M:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)

/-- The actual transverse area-coordinate base metric, defined by the
same meridian's positive squared area radius, axial and lapse profiles. -/
def transverseSplitMetric (p:OrbitPlane):OrbitMatrix:=
  Ernst.CircularNative.sym2 (M.splitR2/M.splitF p.1) 0 ((M.splitAlpha p.1)^2)

/-- The actual squared metric speed of the meridian after changing to
the area coordinate. -/
theorem transverseSplit_metric_speed
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    (deriv transverseAreaInverse z)^2*(M.meridianSpatialSpeed (transverseAreaInverse z))^2=
      M.splitR2/M.splitF z:=by
  have H:=(M.splitPoint_metric hΛ hJ hδ hδπ hη hηπ ha0 hz).1
  have db:deriv M.splitPoint z=deriv transverseAreaInverse z • deriv M.β (transverseAreaInverse z):=
    (((M.β_smooth _ (transverseAreaInverse_closed z)).differentiableAt (by simp)).hasDerivAt.scomp z
      ((transverseAreaInverse_smoothAt hz).differentiableAt (by simp)).hasDerivAt).deriv
  rw [db] at H
  rw [←H,M.meridianSpatialSpeed_sq]
  simp [conformalAreaPair,meridianSigma,meridianProfile,splitPoint]
  ring

/-- Every hypothesis and coefficient refers to the actual transverse
map; in particular the two determinants and local inverse are those of
the native coordinate Jacobian, not of a formal two-by-two proxy. -/
structure TransverseSplitChartData (X:Set ℝ)(Φ:OrbitPlane→OrbitPlane)(u:ℝ→ℝ):Prop where
  domain_open:IsOpen (Ioo (-1:ℝ) 1×ˢX)
  map_smooth:ContDiffOn ℝ ∞ (transverseSplitMap Φ) (Ioo (-1:ℝ) 1×ˢX)
  image:MapsTo (transverseSplitMap Φ) (Ioo (-1:ℝ) 1×ˢX) ((univ:Set ℝ)×ˢIoo 0 Real.pi)
  metric_smooth:∀i j:OrbitSlot,ContDiffOn ℝ 2 (fun p=>M.transverseSplitMetric p i j) (Ioo (-1:ℝ) 1×ˢX)
  native_metric_smooth:∀i j:OrbitSlot,ContDiffOn ℝ 2
    (fun p=>conformalBase 1 (M.v 2∘microscopicEuclidean) p i j) ((univ:Set ℝ)×ˢIoo 0 Real.pi)
  native_metric_symm:∀p∈((univ:Set ℝ)×ˢIoo 0 Real.pi),
    (conformalBase 1 (M.v 2∘microscopicEuclidean) p).IsSymm
  metric_pullback:∀p∈Ioo (-1:ℝ) 1×ˢX,
    let J:=Coordinate.jacobian planarBasis transverseCoordinateProj (transverseSplitMap Φ) p
    M.transverseSplitMetric p=
      J.transpose*conformalBase 1 (M.v 2∘microscopicEuclidean) (transverseSplitMap Φ p)*J
  metric_det:∀p∈Ioo (-1:ℝ) 1×ˢX,0<(M.transverseSplitMetric p).det
  native_metric_det:∀p∈Ioo (-1:ℝ) 1×ˢX,
    0<(conformalBase 1 (M.v 2∘microscopicEuclidean) (transverseSplitMap Φ p)).det
  jacobian_det:∀p∈Ioo (-1:ℝ) 1×ˢX,
    (Coordinate.jacobian planarBasis transverseCoordinateProj (transverseSplitMap Φ) p).det≠0
  derivative_bijective:∀p∈Ioo (-1:ℝ) 1×ˢX,Function.Bijective (fderiv ℝ (transverseSplitMap Φ) p)
  local_inverse:∀p∈Ioo (-1:ℝ) 1×ˢX,∃I:OrbitPlane→OrbitPlane,
    I (transverseSplitMap Φ p)=p∧ContDiffAt ℝ ∞ I (transverseSplitMap Φ p)∧
    (∀ᶠ q in 𝓝 p,I (transverseSplitMap Φ q)=q)∧
    (∀ᶠ q in 𝓝 (transverseSplitMap Φ p),transverseSplitMap Φ (I q)=q)
  time_pos:∀x∈X,0<u x
  lapse:∀p∈Ioo (-1:ℝ) 1×ˢX,
    M.v 0 (microscopicEuclidean (transverseSplitMap Φ p))=M.splitAlpha p.1*u p.2
  axial:∀p∈Ioo (-1:ℝ) 1×ˢX,
    translatedCylinderAxial M.v (microscopicEuclidean (transverseSplitMap Φ p))=
      M.meridianAxial (transverseAreaInverse p.1)
  axial_sq:∀p∈Ioo (-1:ℝ) 1×ˢX,
    (translatedCylinderAxial M.v (microscopicEuclidean (transverseSplitMap Φ p)))^2=M.splitR2*M.splitF p.1
  twist:∀p∈Ioo (-1:ℝ) 1×ˢX,
    -(translatedCylinderTwist J M.v (microscopicEuclidean (transverseSplitMap Φ p)))=M.splitY p.1

/-- Compose an admitted spatial product map with the original minimum
meridian's area coordinate. The hypotheses are precisely the spatial
product coefficients and true nonsingular derivative, on an open
product; neither the spatial coordinate nor its extension is created
by this theorem. -/
theorem transverse_split_chart
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {X:Set ℝ}(hX:IsOpen X)(Φ:OrbitPlane→OrbitPlane)(u:ℝ→ℝ)
    (hΦ:ContDiffOn ℝ ∞ Φ (Ioo (0:ℝ) 1×ˢX))
    (hImage:MapsTo Φ (Ioo (0:ℝ) 1×ˢX) ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (hBij:∀p∈Ioo (0:ℝ) 1×ˢX,Function.Bijective (fderiv ℝ Φ p))
    (hmetric:∀p∈Ioo (0:ℝ) 1×ˢX,
      let a:=M.v 2∘microscopicEuclidean
      let G:=fun i j=>conformalAreaPair 1 a (Φ p) (planeD i Φ p) (planeD j Φ p)
      G 0 0=(M.meridianSpatialSpeed p.1)^2∧G 0 1=0∧G 1 0=0∧
      G 1 1=(M.meridianProfile 0 p.1)^2)
    (hpos:∀x∈X,0<u x)
    (hU:∀p∈Ioo (0:ℝ) 1×ˢX,M.v 0 (microscopicEuclidean (Φ p))=M.meridianProfile 0 p.1*u p.2)
    (hV:∀p∈Ioo (0:ℝ) 1×ˢX,translatedCylinderAxial M.v (microscopicEuclidean (Φ p))=M.meridianAxial p.1)
    (hY:∀p∈Ioo (0:ℝ) 1×ˢX,translatedCylinderTwist J M.v (microscopicEuclidean (Φ p))=
      translatedCylinderTwist J M.v (microscopicEuclidean (M.β p.1))):
    M.TransverseSplitChartData X Φ u := by
  let O:=Ioo (-1:ℝ) 1×ˢX
  let O₀:=Ioo (0:ℝ) 1×ˢX
  let B:=(univ:Set ℝ)×ˢIoo 0 Real.pi
  let T:=transverseSplitArgument
  let Ψ:=transverseSplitMap Φ
  let a:=M.v 2∘microscopicEuclidean
  let G:=conformalBase 1 a
  let g:=M.transverseSplitMetric
  let jac:=Coordinate.jacobian planarBasis transverseCoordinateProj Ψ
  have Oo:IsOpen O:=isOpen_Ioo.prod hX
  have O₀o:IsOpen O₀:=isOpen_Ioo.prod hX
  have Timg:MapsTo T O O₀:=fun _ hp=>⟨transverseAreaInverse_interior hp.1,hp.2⟩
  have Ts:ContDiffOn ℝ ∞ T O:=fun p hp=>(transverseSplitArgument_smoothAt hp.1).contDiffWithinAt
  have Ψs:ContDiffOn ℝ ∞ Ψ O:=hΦ.comp Ts Timg
  have Ψimg:MapsTo Ψ O B:=hImage.comp Timg
  have gs:∀i j:OrbitSlot,ContDiffOn ℝ 2 (fun p=>g p i j) O:=by
    intro i j p hp
    have Fs:ContDiffAt ℝ ∞ (fun p:OrbitPlane=>M.splitR2/M.splitF p.1) p:=
      contDiffAt_const.div ((M.splitF_smoothAt hη hp.1).comp p contDiffAt_fst) (M.splitF_pos hp.1).ne'
    have As:ContDiffAt ℝ ∞ (fun p:OrbitPlane=>(M.splitAlpha p.1)^2) p:=
      ((M.splitAlpha_smoothAt hη hp.1).comp p contDiffAt_fst).pow 2
    fin_cases i <;> fin_cases j
    · simpa [g,transverseSplitMetric,Ernst.CircularNative.sym2] using
        (Fs.of_le (show (2:ℕ∞ω)≤∞ by simp)).contDiffWithinAt (s:=O)
    · simpa [g,transverseSplitMetric,Ernst.CircularNative.sym2] using
        (contDiffWithinAt_const : ContDiffWithinAt ℝ 2 (fun _:OrbitPlane=>(0:ℝ)) O p)
    · simpa [g,transverseSplitMetric,Ernst.CircularNative.sym2] using
        (contDiffWithinAt_const : ContDiffWithinAt ℝ 2 (fun _:OrbitPlane=>(0:ℝ)) O p)
    · simpa [g,transverseSplitMetric,Ernst.CircularNative.sym2] using
        (As.of_le (show (2:ℕ∞ω)≤∞ by simp)).contDiffWithinAt (s:=O)
  have aS:ContDiffOn ℝ ∞ a B:=
    (M.member.1 2).comp microscopicEuclidean_smooth.contDiffOn
      (fun p hp=>⟨by change -η<p.2;linarith [hp.2.1],by change p.2<Real.pi+η;linarith [hp.2.2]⟩)
  have Gs:∀i j:OrbitSlot,ContDiffOn ℝ 2 (fun p=>G p i j) B:=by
    intro i j
    have Es:ContDiffOn ℝ 2 (fun p=>Real.exp (2*a p)) B:=
      ((contDiffOn_const.mul aS).exp).of_le (by simp)
    fin_cases i <;> fin_cases j
    · simpa [G,conformalBase,Ernst.CircularNative.sym2] using Es
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact Es
  have Gsym:∀p∈B,(G p).IsSymm:=by
    intro p _
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have coeff(p:OrbitPlane)(hp:p∈O)(i j:OrbitSlot):
      g p i j=conformalAreaPair 1 a (Ψ p) (planeD i Ψ p) (planeD j Ψ p):=by
    let t:=transverseAreaInverse p.1
    let d:=deriv transverseAreaInverse p.1
    have q:T p∈O₀:=Timg hp
    have hD: DifferentiableAt ℝ Φ (t,p.2):=
      (hΦ.contDiffAt (O₀o.mem_nhds q)).differentiableAt (by simp)
    have hE:DifferentiableAt ℝ Ψ p:=(Ψs.contDiffAt (Oo.mem_nhds hp)).differentiableAt (by simp)
    have D₀:planeD 0 Ψ p=d • planeD 0 Φ (T p):=by
      have H0:HasDerivAt (fun s:ℝ=>Φ (s,p.2)) (planeD 0 Φ (T p)) t:=planeD_space_section hD
      have H:=H0.scomp p.1 ((transverseAreaInverse_smoothAt hp.1).differentiableAt (by simp)).hasDerivAt
      change HasDerivAt (fun s:ℝ=>Ψ (s,p.2)) (d • planeD 0 Φ (T p)) p.1 at H
      exact (planeD_space_section hE).unique H
    have D₁:planeD 1 Ψ p=planeD 1 Φ (T p):=by
      have H:HasDerivAt (fun x:ℝ=>Ψ (p.1,x)) (planeD 1 Φ (T p)) p.2:=planeD_time_section hD
      exact (planeD_time_section hE).unique H
    obtain ⟨h00,h01,h10,h11⟩:=hmetric (T p) q
    change conformalAreaPair 1 a (Φ (T p)) (planeD 0 Φ (T p)) (planeD 0 Φ (T p))=(M.meridianSpatialSpeed t)^2 at h00
    change conformalAreaPair 1 a (Φ (T p)) (planeD 0 Φ (T p)) (planeD 1 Φ (T p))=0 at h01
    change conformalAreaPair 1 a (Φ (T p)) (planeD 1 Φ (T p)) (planeD 0 Φ (T p))=0 at h10
    change conformalAreaPair 1 a (Φ (T p)) (planeD 1 Φ (T p)) (planeD 1 Φ (T p))=(M.meridianProfile 0 t)^2 at h11
    fin_cases i <;> fin_cases j
    · change g p 0 0=conformalAreaPair 1 a (Ψ p) (planeD 0 Ψ p) (planeD 0 Ψ p)
      rw [D₀,show Ψ p=Φ (T p) by rfl]
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,h00]
      simp [g,transverseSplitMetric,Ernst.CircularNative.sym2]
      rw [←M.transverseSplit_metric_speed hΛ hJ hδ hδπ hη hηπ ha0 hp.1]
      change d^2*(M.meridianSpatialSpeed t)^2=_
      ring
    · change g p 0 1=conformalAreaPair 1 a (Ψ p) (planeD 0 Ψ p) (planeD 1 Ψ p)
      rw [D₀,D₁,map_smul,_root_.smul_apply,smul_eq_mul,show Ψ p=Φ (T p) by rfl,h01,mul_zero]
      simp [g,transverseSplitMetric,Ernst.CircularNative.sym2]
    · change g p 1 0=conformalAreaPair 1 a (Ψ p) (planeD 1 Ψ p) (planeD 0 Ψ p)
      rw [D₀,D₁,map_smul,smul_eq_mul,show Ψ p=Φ (T p) by rfl,h10,mul_zero]
      simp [g,transverseSplitMetric,Ernst.CircularNative.sym2]
    · change g p 1 1=conformalAreaPair 1 a (Ψ p) (planeD 1 Ψ p) (planeD 1 Ψ p)
      rw [D₁,show Ψ p=Φ (T p) by rfl,h11]
      simp [g,transverseSplitMetric,Ernst.CircularNative.sym2,splitAlpha,t]
  have pull(p:OrbitPlane)(hp:p∈O):g p=(jac p).transpose*G (Ψ p)*jac p:=by
    ext i j
    rw [transverseCoordinate_pullback_entry a Ψ p i j]
    exact coeff p hp i j
  have gd(p:OrbitPlane)(hp:p∈O):0<(g p).det:=by
    have h:=M.splitF_pos hp.1
    have hα:=M.splitAlpha_positive p.1
    simp [g,transverseSplitMetric,Ernst.CircularNative.sym2,Matrix.det_fin_two]
    exact mul_pos (div_pos M.splitR2_pos h) (sq_pos_of_pos hα)
  have Gd(p:OrbitPlane)(hp:p∈O):0<(G (Ψ p)).det:=by
    simp [G,conformalBase,Ernst.CircularNative.sym2,Matrix.det_fin_two]
  have jd(p:OrbitPlane)(hp:p∈O):(jac p).det≠0:=by
    intro h
    have E:=congrArg Matrix.det (pull p hp)
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,zero_mul,mul_zero] at E
    exact (gd p hp).ne' E
  have bij(p:OrbitPlane)(hp:p∈O):Function.Bijective (fderiv ℝ Ψ p):=by
    have H:=fderiv_comp p
      ((hΦ.contDiffAt (O₀o.mem_nhds (Timg hp))).differentiableAt (by simp))
      ((Ts.contDiffAt (Oo.mem_nhds hp)).differentiableAt (by simp))
    change fderiv ℝ Ψ p=_ at H
    rw [H]
    exact (hBij _ (Timg hp)).comp (transverseSplitArgument_fderiv_bijective hp.1)
  have inv(p:OrbitPlane)(hp:p∈O):∃I:OrbitPlane→OrbitPlane,
      I (Ψ p)=p∧ContDiffAt ℝ ∞ I (Ψ p)∧
        (∀ᶠ q in 𝓝 p,I (Ψ q)=q)∧(∀ᶠ q in 𝓝 (Ψ p),Ψ (I q)=q):=by
    let L:OrbitPlane≃L[ℝ]OrbitPlane:=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ p).toLinearMap (bij p hp).1).toContinuousLinearEquiv
    have C:ContDiffAt ℝ ∞ Ψ p:=Ψs.contDiffAt (Oo.mem_nhds hp)
    have H:HasFDerivAt Ψ (L:OrbitPlane→L[ℝ]OrbitPlane) p:=by
      have E:(L:OrbitPlane→L[ℝ]OrbitPlane)=fderiv ℝ Ψ p:=by
        apply ContinuousLinearMap.ext
        intro z
        change L z=fderiv ℝ Ψ p z
        simp [L]
      rw [E]
      exact (C.differentiableAt (by simp)).hasFDerivAt
    let I:=C.localInverse H (by simp)
    have e₀:∀ᶠ q in 𝓝 p,I (Ψ q)=q:=(C.hasStrictFDerivAt' H (by simp)).eventually_left_inverse
    exact ⟨I,e₀.self_of_nhds,C.to_localInverse H (by simp),e₀,
      (C.hasStrictFDerivAt' H (by simp)).eventually_right_inverse⟩
  refine ⟨Oo,Ψs,Ψimg,gs,Gs,Gsym,pull,gd,Gd,jd,bij,inv,hpos,?_,?_,?_,?_⟩
  · intro p hp
    exact hU (T p) (Timg hp)
  · intro p hp
    exact hV (T p) (Timg hp)
  · intro p hp
    change (translatedCylinderAxial M.v (microscopicEuclidean (Φ (T p))))^2=M.splitR2*M.splitF p.1
    rw [hV (T p) (Timg hp)]
    change (M.meridianAxial (transverseAreaInverse p.1))^2=M.splitR2*M.splitF p.1
    unfold splitF
    field_simp [M.splitR2_pos.ne']
  · intro p hp
    change -translatedCylinderTwist J M.v (microscopicEuclidean (Φ (T p)))=M.splitY p.1
    rw [hY (T p) (Timg hp)]
    rfl

end ActualTranslatedCylinderMinimumMeridian
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
