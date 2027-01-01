/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSignedConformalExtension
import Mathlib.Tactic

/-! # Even potential from the genuine new conformal extension

The potential uses the nonnegative distance to the edge; it does not
assume the new conformal extension is even. The actual absolute-value
fold and the true three- and four-dimensional radial projections are
Lipschitz. On the positive side the potential is unchanged, and the
old lifted source agrees almost everywhere because the radial axis
is genuinely null. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def staticCornerNormalFold (z:E₂):E₂:=microscopicEuclidean (z 0,|z 1|)

def staticCornerEvenPotential (Λ Dstar:ℝ)(Sconf:E₂→ℝ)(z:E₂):ℝ:=
  2*Λ*Dstar*Real.exp (2*Sconf (staticCornerNormalFold z))

theorem staticCornerNormalFold_distance (x y:E₂):
    dist (staticCornerNormalFold x) (staticCornerNormalFold y)≤2*dist x y:=by
  have E:staticCornerNormalFold x-staticCornerNormalFold y=
      microscopicEuclidean (x 0-y 0,|x 1|-|y 1|):=by
    ext i;fin_cases i <;> simp [staticCornerNormalFold,microscopicEuclidean]
  have h0:=microscopic_coordinate_abs_le (x-y) 0
  have h1:=microscopic_coordinate_abs_le (x-y) 1
  have H:abs (|x 1|-|y 1|)≤|x 1-y 1|:=by
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (x 1) (y 1)
  rw [dist_eq_norm,dist_eq_norm,E]
  refine (microscopicEuclidean_norm_le _).trans ?_
  change |x 0-y 0|≤‖x-y‖ at h0
  change |x 1-y 1|≤‖x-y‖ at h1
  linarith

private theorem staticCornerNormalFold_axis (s:ℝ):
    staticCornerNormalFold (microscopicEuclidean (s,0))=microscopicEuclidean (s,0):=by
  ext i;fin_cases i <;> simp [staticCornerNormalFold,microscopicEuclidean]

private theorem exp_interval_lipschitz {M:ℝ} {a b:ℝ}
    (ha:a∈Icc (-2*M) (2*M))(hb:b∈Icc (-2*M) (2*M)):
    |Real.exp a-Real.exp b|≤Real.exp (2*M)*|a-b|:=by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-2*M) (2*M)).norm_image_sub_le_of_norm_deriv_le (f:=Real.exp)
      (fun x _=>(Real.hasDerivAt_exp x).differentiableAt)
      (fun x hx=>by rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr hx.2)
      hb ha

/-- A true common Lipschitz ceiling on all small signed balls,
including the axis. The conformal field is only assumed C¹,
not even. -/
theorem staticCornerEvenPotential_lipschitz {Λ Dstar R a M W:ℝ}
    (hΛ:0<Λ)(hD:0<Dstar)(_hR:0<R)(ha:0<a)(haR:2*a≤R/4)
    (_hM:0≤M)(hW:0≤W)(Sconf:E₂→ℝ)
    (hS:ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-R/2) (R/2)))
    (hB:∀z:E₂,|z 1|≤R/4→|Sconf z|≤M∧‖fderiv ℝ Sconf z‖≤W):
    ∀t:ℝ,let A:=closedBall (microscopicEuclidean (t,0)) a
      let Q:=staticCornerEvenPotential Λ Dstar Sconf
      (∀z∈A,0<Q z∧Q z≤2*Λ*Dstar*Real.exp (2*M))∧
      (∀x∈A,∀y∈A,|Q x-Q y|≤8*Λ*Dstar*Real.exp (2*M)*W*dist x y):=by
  intro t A Q
  let c:=microscopicEuclidean (t,0)
  let B:=closedBall c (2*a)
  let V:=nativeCornerStrip (-R/2) (R/2)
  have hf:MapsTo staticCornerNormalFold A B:=by
    intro z hz
    change dist (staticCornerNormalFold z) (microscopicEuclidean (t,0))≤2*a
    rw [←staticCornerNormalFold_axis t]
    exact (staticCornerNormalFold_distance z c).trans (by linarith [show dist z c≤a from hz])
  have hmargin(z:E₂)(hz:z∈B):|z 1|≤R/4:=by
    have H:=microscopic_coordinate_abs_le (z-c) 1
    change |z 1-0|≤‖z-c‖ at H
    rw [sub_zero] at H
    exact (H.trans hz).trans haR
  have hsub:B⊆V:=by
    intro z hz
    have J:=abs_le.mp (hmargin z hz)
    exact ⟨by linarith [J.1],by linarith [J.2]⟩
  have hLip(x:E₂)(hx:x∈B)(y:E₂)(hy:y∈B):|Sconf x-Sconf y|≤W*dist x y:=by
    have H:=(convex_closedBall c (2*a)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hS.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hsub hz))).differentiableAt (by simp))
      (fun z hz=>(hB z (hmargin z hz)).2) hy hx
    simpa only [Real.norm_eq_abs,dist_eq_norm] using H
  refine ⟨?_,?_⟩
  · intro z hz
    have H:=le_of_abs_le ((hB (staticCornerNormalFold z) (hmargin _ (hf hz))).1)
    change 0<2*Λ*Dstar*Real.exp (2*Sconf (staticCornerNormalFold z))∧_
    refine ⟨by positivity,?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · intro x hx y hy
    let x':=staticCornerNormalFold x
    let y':=staticCornerNormalFold y
    have hx':x'∈B:=hf hx
    have hy':y'∈B:=hf hy
    have Hx:=abs_le.mp ((hB x' (hmargin x' hx')).1)
    have Hy:=abs_le.mp ((hB y' (hmargin y' hy')).1)
    have Hexp:=exp_interval_lipschitz (M:=M) (a:=2*Sconf x') (b:=2*Sconf y')
      ⟨by linarith [Hx.1],by linarith [Hx.2]⟩ ⟨by linarith [Hy.1],by linarith [Hy.2]⟩
    have Hdist:=staticCornerNormalFold_distance x y
    have Hxy:|Sconf x'-Sconf y'|≤W*(2*dist x y):=
      (hLip x' hx' y' hy').trans (mul_le_mul_of_nonneg_left Hdist hW)
    calc
      |Q x-Q y|=2*Λ*Dstar*|Real.exp (2*Sconf x')-Real.exp (2*Sconf y')|:=by
        change |2*Λ*Dstar*Real.exp (2*Sconf x')-2*Λ*Dstar*Real.exp (2*Sconf y')|=_
        rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity:0≤2*Λ*Dstar)]
      _≤2*Λ*Dstar*(Real.exp (2*M)*|2*Sconf x'-2*Sconf y'|):=
        mul_le_mul_of_nonneg_left Hexp (by positivity)
      _=4*Λ*Dstar*Real.exp (2*M)*|Sconf x'-Sconf y'|:=by
        rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        ring
      _≤4*Λ*Dstar*Real.exp (2*M)*(W*(2*dist x y)):=
        mul_le_mul_of_nonneg_left Hxy (by positivity)
      _=_:=by ring

/-- The actual normal-distance coordinate in two variables of the
three-dimensional radial lift. -/
def staticCornerRadialInput3 (t:ℝ)(z:E₃):E₂:=
  microscopicEuclidean (t+(radialPoint z).2,(radialPoint z).1)

/-- The actual normal-distance coordinate in two variables of the
four-dimensional radial lift. -/
def staticCornerRadialInput4 (t:ℝ)(z:E₄):E₂:=
  microscopicEuclidean (t+(radialPoint4 z).2,(radialPoint4 z).1)

theorem staticCornerRadialInput3_distance (t:ℝ)(x y:E₃):
    dist (staticCornerRadialInput3 t x) (staticCornerRadialInput3 t y)≤2*dist x y:=by
  have hp:‖radialProj (x-y)‖≤‖x-y‖:=by
    nlinarith [radialSplit3_norm_sq (x-y),norm_nonneg (radialProj (x-y)),norm_nonneg (x-y),sq_nonneg ((x-y) 2)]
  have ht:|x 2-y 2|≤‖x-y‖:=by
    have J:=radialSplit3_norm_sq (x-y)
    change ‖x-y‖^2=‖radialProj (x-y)‖^2+(x 2-y 2)^2 at J
    nlinarith [J,norm_nonneg (x-y),abs_nonneg (x 2-y 2),sq_abs (x 2-y 2),sq_nonneg ‖radialProj (x-y)‖]
  have H:|‖radialProj x‖-‖radialProj y‖|≤‖x-y‖:=
    (abs_norm_sub_norm_le _ _).trans (by rw [←map_sub];exact hp)
  have E:staticCornerRadialInput3 t x-staticCornerRadialInput3 t y=
      microscopicEuclidean (x 2-y 2,‖radialProj x‖-‖radialProj y‖):=by
    ext i;fin_cases i <;> simp [staticCornerRadialInput3,radialPoint,microscopicEuclidean]
  rw [dist_eq_norm,dist_eq_norm,E]
  exact (microscopicEuclidean_norm_le _).trans (by linarith)

theorem staticCornerRadialInput4_distance (t:ℝ)(x y:E₄):
    dist (staticCornerRadialInput4 t x) (staticCornerRadialInput4 t y)≤2*dist x y:=by
  have hp:‖radialProj4 (x-y)‖≤‖x-y‖:=by
    nlinarith [radialSplit4_norm_sq (x-y),norm_nonneg (radialProj4 (x-y)),norm_nonneg (x-y),sq_nonneg ((x-y) 3)]
  have ht:|x 3-y 3|≤‖x-y‖:=by
    have J:=radialSplit4_norm_sq (x-y)
    change ‖x-y‖^2=‖radialProj4 (x-y)‖^2+(x 3-y 3)^2 at J
    nlinarith [J,norm_nonneg (x-y),abs_nonneg (x 3-y 3),sq_abs (x 3-y 3),sq_nonneg ‖radialProj4 (x-y)‖]
  have H:|‖radialProj4 x‖-‖radialProj4 y‖|≤‖x-y‖:=
    (abs_norm_sub_norm_le _ _).trans (by rw [←map_sub];exact hp)
  have E:staticCornerRadialInput4 t x-staticCornerRadialInput4 t y=
      microscopicEuclidean (x 3-y 3,‖radialProj4 x‖-‖radialProj4 y‖):=by
    ext i;fin_cases i <;> simp [staticCornerRadialInput4,radialPoint4,microscopicEuclidean]
  rw [dist_eq_norm,dist_eq_norm,E]
  exact (microscopicEuclidean_norm_le _).trans (by linarith)

def staticCornerEvenPotential3 (Λ Dstar t:ℝ)(Sconf:E₂→ℝ)(z:E₃):ℝ:=
  staticCornerEvenPotential Λ Dstar Sconf (staticCornerRadialInput3 t z)

def staticCornerEvenPotential4 (Λ Dstar t:ℝ)(Sconf:E₂→ℝ)(z:E₄):ℝ:=
  staticCornerEvenPotential Λ Dstar Sconf (staticCornerRadialInput4 t z)

/-- Both true radial potentials have common value and Lipschitz
ceilings at every time center. -/
theorem staticCornerEvenPotential_radial_bounds {Λ Dstar R a M W:ℝ}
    (hΛ:0<Λ)(hD:0<Dstar)(hR:0<R)(ha:0<a)(haR:4*a≤R/4)
    (hM:0≤M)(hW:0≤W)(Sconf:E₂→ℝ)
    (hS:ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-R/2) (R/2)))
    (hB:∀z:E₂,|z 1|≤R/4→|Sconf z|≤M∧‖fderiv ℝ Sconf z‖≤W):
    ∀t:ℝ,
      let Q₃:=staticCornerEvenPotential3 Λ Dstar t Sconf
      let Q₄:=staticCornerEvenPotential4 Λ Dstar t Sconf
      let Mq:=2*Λ*Dstar*Real.exp (2*M)
      let Lq:=16*Λ*Dstar*Real.exp (2*M)*W
      (∀z∈closedBall (0:E₃) a,0<Q₃ z∧Q₃ z≤Mq)∧
      (∀x∈closedBall (0:E₃) a,∀y∈closedBall (0:E₃) a,|Q₃ x-Q₃ y|≤Lq*dist x y)∧
      (∀z∈closedBall (0:E₄) a,0<Q₄ z∧Q₄ z≤Mq)∧
      (∀x∈closedBall (0:E₄) a,∀y∈closedBall (0:E₄) a,|Q₄ x-Q₄ y|≤Lq*dist x y):=by
  intro t Q₃ Q₄ Mq Lq
  let c:=microscopicEuclidean (t,0)
  have h3:MapsTo (staticCornerRadialInput3 t) (closedBall (0:E₃) a) (closedBall c (2*a)):=by
    intro z hz
    have E:staticCornerRadialInput3 t 0=c:=by simp [staticCornerRadialInput3,radialPoint,c]
    change dist (staticCornerRadialInput3 t z) c≤2*a
    rw [←E]
    exact (staticCornerRadialInput3_distance t z 0).trans (by linarith [show dist z 0≤a from hz])
  have h4:MapsTo (staticCornerRadialInput4 t) (closedBall (0:E₄) a) (closedBall c (2*a)):=by
    intro z hz
    have E:staticCornerRadialInput4 t 0=c:=by simp [staticCornerRadialInput4,radialPoint4,c]
    change dist (staticCornerRadialInput4 t z) c≤2*a
    rw [←E]
    exact (staticCornerRadialInput4_distance t z 0).trans (by linarith [show dist z 0≤a from hz])
  have H:=staticCornerEvenPotential_lipschitz hΛ hD hR (by positivity:0<2*a)
    (by linarith:2*(2*a)≤R/4) hM hW Sconf hS hB t
  refine ⟨fun z hz=>H.1 _ (h3 hz),?_,fun z hz=>H.1 _ (h4 hz),?_⟩
  · intro x hx y hy
    calc
      _≤8*Λ*Dstar*Real.exp (2*M)*W*dist (staticCornerRadialInput3 t x) (staticCornerRadialInput3 t y):=
        H.2 _ (h3 hx) _ (h3 hy)
      _≤8*Λ*Dstar*Real.exp (2*M)*W*(2*dist x y):=
        mul_le_mul_of_nonneg_left (staticCornerRadialInput3_distance t x y) (by positivity)
      _=_:=by dsimp [Lq];ring
  · intro x hx y hy
    calc
      _≤8*Λ*Dstar*Real.exp (2*M)*W*dist (staticCornerRadialInput4 t x) (staticCornerRadialInput4 t y):=
        H.2 _ (h4 hx) _ (h4 hy)
      _≤8*Λ*Dstar*Real.exp (2*M)*W*(2*dist x y):=
        mul_le_mul_of_nonneg_left (staticCornerRadialInput4_distance t x y) (by positivity)
      _=_:=by dsimp [Lq];ring

private theorem staticCorner_inward_chart_eq (t:ℝ)(upper:Bool)(q:OrbitPlane):
    polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t+q.2,q.1))=
      staticEdgeOrbitChart t upper q:=by
  rw [staticEdgeOrbitChart_coords]
  ext i
  fin_cases i
  · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t+q.2,q.1))) 0=t+q.2
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).1]
    simp [microscopicEuclidean]
  · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t+q.2,q.1))) 1=
      (if upper then Real.pi/2-q.1 else q.1)
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).2]
    cases upper <;> simp [cornerNormalOffset,microscopicEuclidean,sub_eq_add_neg]

/-- The true original potential equals the new even potential
off the radial axis, and hence the old lifted source equals the
new bounded-coefficient source almost everywhere. -/
theorem staticCornerEvenPotential_radial_source_ae {Λ Dstar R a:ℝ}
    (_ha:0<a)(haR:a≤R/2)(v σ Sconf:E₂→ℝ)(t:ℝ)(upper:Bool)
    (he:∀z∈nativeCornerStrip 0 (R/2),Sconf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    let gp:=staticEdgeCoefficient v t upper
    let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t upper
    (lift3 (fun q=>gp q*Qe q/2))=ᵐ[volume.restrict (ball (0:E₃) a)]
      (fun z=>lift3 gp z*staticCornerEvenPotential3 Λ Dstar t Sconf z/2)∧
    (lift4 (fun q=>Qe q*gp q))=ᵐ[volume.restrict (ball (0:E₄) a)]
      (fun z=>staticCornerEvenPotential4 Λ Dstar t Sconf z*lift4 gp z):=by
  intro gp Qe
  have hQ(q:OrbitPlane)(hq:0<q.1)(hqR:q.1<R/2):
      staticCornerEvenPotential Λ Dstar Sconf (microscopicEuclidean (t+q.2,q.1))=Qe q:=by
    have hz:microscopicEuclidean (t+q.2,q.1)∈nativeCornerStrip 0 (R/2):=⟨hq,hqR⟩
    have E:staticCornerNormalFold (microscopicEuclidean (t+q.2,q.1))=microscopicEuclidean (t+q.2,q.1):=by
      ext i;fin_cases i <;> simp [staticCornerNormalFold,microscopicEuclidean,abs_of_pos hq]
    unfold staticCornerEvenPotential
    rw [E,he _ hz,staticCorner_inward_chart_eq]
    rfl
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball,
      ae_mono Measure.restrict_le_self radialProj_ae_ne_zero] with z hz h0
    have hP:‖radialProj z‖≤‖z‖:=by nlinarith [radialSplit3_norm_sq z,norm_nonneg (radialProj z),norm_nonneg z,sq_nonneg (z 2)]
    have H:=hQ (radialPoint z) (norm_pos_iff.mpr h0) (hP.trans_lt ((mem_ball_zero_iff.mp hz).trans_le haR))
    change gp (radialPoint z)*Qe (radialPoint z)/2=
      gp (radialPoint z)*staticCornerEvenPotential Λ Dstar Sconf (microscopicEuclidean (t+(radialPoint z).2,(radialPoint z).1))/2
    rw [H]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball,
      ae_mono Measure.restrict_le_self radialProj4_ae_ne_zero] with z hz h0
    have hP:‖radialProj4 z‖≤‖z‖:=by nlinarith [radialSplit4_norm_sq z,norm_nonneg (radialProj4 z),norm_nonneg z,sq_nonneg (z 3)]
    have H:=hQ (radialPoint4 z) (norm_pos_iff.mpr h0) (hP.trans_lt ((mem_ball_zero_iff.mp hz).trans_le haR))
    change Qe (radialPoint4 z)*gp (radialPoint4 z)=
      staticCornerEvenPotential Λ Dstar Sconf (microscopicEuclidean (t+(radialPoint4 z).2,(radialPoint4 z).1))*gp (radialPoint4 z)
    rw [H]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
