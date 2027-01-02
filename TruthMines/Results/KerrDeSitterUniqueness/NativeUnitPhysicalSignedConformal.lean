/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalSigmaEquation
import all TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowSigmaFromFourthMoment
import Mathlib.Tactic

/-! # The actual conformal equation on signed unit physical charts

Active radial coordinates are allowed to cross their genuine
reflected axes. Inactive coordinates stay in their principal
interval. The original smooth factors remain positive on this
signed box; their logarithmic derivatives and the sigma equation
are transported by the actual scalar reflection identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Literal signed box containing the entire physical disk of radius
twice R, with separate strict principal margins for inactive axes. -/
def unitPhysicalSignedBox (R:ℝ):Set OrbitPlane:=
  Ioo (-2*R) (2*R) ×ˢ Ioo (-2*R) (2*R)

/-- Actual geometric margins of the four unit physical chart types. -/
def UnitPhysicalSignedMargins (S:Space)(i j:Bool)(c d R:ℝ):Prop:=
  0<R ∧ (if i then 2*R<S.μ*Real.pi else 2*R<c∧c+2*R<S.μ*Real.pi) ∧
    (if j then 2*R<Real.pi else 2*R<d∧d+2*R<Real.pi)

private theorem signed_ratio_pos {t:ℝ}(ht:|t|<Real.pi):0<sineRatio t:=by
  by_cases h:0≤t
  · exact sineRatio_pos ⟨h,by simpa [abs_of_nonneg h] using ht⟩
  · rw [←sineRatio_even]
    exact sineRatio_pos ⟨by linarith,by simpa [abs_of_neg (lt_of_not_ge h)] using ht⟩

private theorem signed_box_abs {R:ℝ}{p:OrbitPlane}(hp:p∈unitPhysicalSignedBox R):
    |p.1|<2*R ∧ |p.2|<2*R:=by
  exact ⟨abs_lt.mpr (by simpa [unitPhysicalSignedBox,mem_Ioo,neg_mul] using hp.1),
    abs_lt.mpr (by simpa [unitPhysicalSignedBox,mem_Ioo,neg_mul] using hp.2)⟩

/-- Both actual divided lapse and axial factors stay positive on
the signed chart, including the active radial axes. -/
theorem unitPhysical_signed_factor_pos (S:Space)(i j right north:Bool)(c d:ℝ)
    {R:ℝ}(hm:UnitPhysicalSignedMargins S i j c d R){p:OrbitPlane}
    (hp:p∈unitPhysicalSignedBox R):
    0<unitPhysicalLapseFactor S i j right north c d p ∧
      0<unitPhysicalAxialFactor S i j right north c d p:=by
  obtain ⟨hx,hy⟩:=signed_box_abs hp
  constructor
  · unfold unitPhysicalLapseFactor
    apply mul_pos _ (uProfile_pos S _)
    cases i
    · have H:2*R<c∧c+2*R<S.μ*Real.pi:=hm.2.1
      simp only [Bool.false_eq_true,ite_false]
      rw [unitPhysicalChart_coords]
      simp only [Bool.false_eq_true,ite_false]
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos (by linarith [(abs_lt.mp hx).1,H.1]) S.μ_pos
      · exact (div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_lt.mp hx).2,H.2])
    · have H:2*R<S.μ*Real.pi:=hm.2.1
      simp only [ite_true]
      refine mul_pos (inv_pos.mpr S.μ_pos) (signed_ratio_pos ?_)
      rw [abs_div,abs_of_pos S.μ_pos]
      exact (div_lt_iff₀ S.μ_pos).2 (by linarith)
  · unfold unitPhysicalAxialFactor
    apply mul_pos _ (vProfile_pos S _)
    cases j
    · have H:2*R<d∧d+2*R<Real.pi:=hm.2.2
      simp only [Bool.false_eq_true,ite_false]
      rw [unitPhysicalChart_coords]
      simp only [Bool.false_eq_true,ite_false]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hy).1,H.1])
        (by linarith [(abs_lt.mp hy).2,H.2])
    · have H:2*R<Real.pi:=hm.2.2
      simp only [ite_true]
      exact signed_ratio_pos (hy.trans H)

theorem unitPhysical_signed_box_open (R:ℝ):IsOpen (unitPhysicalSignedBox R):=
  isOpen_Ioo.prod isOpen_Ioo

/-- A positive-side point of an admissible signed box maps to the
actual principal exterior. -/
theorem unitPhysical_signed_positive_exterior (S:Space)(i j right north:Bool)(c d:ℝ)
    {R:ℝ}(hm:UnitPhysicalSignedMargins S i j c d R){p:OrbitPlane}
    (hp:p∈unitPhysicalSignedBox R)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    unitPhysicalChart S i j right north c d p∈Exterior:=by
  obtain ⟨hpx,hpy⟩:=signed_box_abs hp
  rw [unitPhysicalChart_coords]
  constructor
  · cases i
    · have H:2*R<c∧c+2*R<S.μ*Real.pi:=hm.2.1
      exact ⟨div_pos (by linarith [(abs_lt.mp hpx).1,H.1]) S.μ_pos,
        (div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_lt.mp hpx).2,H.2])⟩
    · have H:2*R<S.μ*Real.pi:=hm.2.1
      have h0:0<p.1/S.μ:=div_pos (hx rfl) S.μ_pos
      have h1:p.1/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_lt.mp hpx).2,H])
      cases right
      · exact ⟨h0,h1⟩
      · change 0<Real.pi-p.1/S.μ ∧ Real.pi-p.1/S.μ<Real.pi
        exact ⟨by linarith,by linarith⟩
  · cases j
    · have H:2*R<d∧d+2*R<Real.pi:=hm.2.2
      change 0<d+p.2 ∧ d+p.2<Real.pi
      exact ⟨by linarith [(abs_lt.mp hpy).1,H.1],by linarith [(abs_lt.mp hpy).2,H.2]⟩
    · have H:2*R<Real.pi:=hm.2.2
      have h0:=hy rfl
      have h1:p.2<Real.pi:=by linarith [(abs_lt.mp hpy).2,H]
      cases north
      · change 0<Real.pi-p.2 ∧ Real.pi-p.2<Real.pi
        exact ⟨by linarith,by linarith⟩
      · exact ⟨h0,h1⟩

private theorem unitPhysical_field_evenX {f:OrbitPlane→ℝ}(he:IsReflectedEven2D f)
    (S:Space)(j right north:Bool)(c d x y:ℝ):
    f (unitPhysicalChart S true j right north c d (-x,y))=
      f (unitPhysicalChart S true j right north c d (x,y)):=by
  rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
  cases right
  · simp only [Bool.false_eq_true,ite_false,ite_true,neg_div]
    exact (he _ _).1
  · simp only [ite_true,neg_div]
    rw [show Real.pi- -(x/S.μ)=2*Real.pi-(Real.pi-x/S.μ) by ring]
    exact (he _ _).2.1

private theorem unitPhysical_field_evenY {f:OrbitPlane→ℝ}(he:IsReflectedEven2D f)
    (S:Space)(i right north:Bool)(c d x y:ℝ):
    f (unitPhysicalChart S i true right north c d (x,-y))=
      f (unitPhysicalChart S i true right north c d (x,y)):=by
  rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
  cases north
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [show Real.pi- -y=2*Real.pi-(Real.pi-y) by ring]
    exact (he _ _).2.2.2
  · simp only [ite_true]
    exact (he _ _).2.2.1

theorem unitPhysical_signed_factors_evenX (S:Space)(j right north:Bool)(c d x y:ℝ):
    unitPhysicalLapseFactor S true j right north c d (-x,y)=
      unitPhysicalLapseFactor S true j right north c d (x,y) ∧
    unitPhysicalAxialFactor S true j right north c d (-x,y)=
      unitPhysicalAxialFactor S true j right north c d (x,y):=by
  constructor
  · unfold unitPhysicalLapseFactor
    simp only [ite_true,neg_div,sineRatio_even,
      unitPhysical_field_evenX S.u₀_reflected S j right north c d x y]
  · unfold unitPhysicalAxialFactor
    rw [unitPhysical_field_evenX S.v₀_reflected S j right north c d x y]
    have H:(unitPhysicalChart S true j right north c d (-x,y)).2=
        (unitPhysicalChart S true j right north c d (x,y)).2:=by
      rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
    rw [H]

theorem unitPhysical_signed_factors_evenY (S:Space)(i right north:Bool)(c d x y:ℝ):
    unitPhysicalLapseFactor S i true right north c d (x,-y)=
      unitPhysicalLapseFactor S i true right north c d (x,y) ∧
    unitPhysicalAxialFactor S i true right north c d (x,-y)=
      unitPhysicalAxialFactor S i true right north c d (x,y):=by
  constructor
  · unfold unitPhysicalLapseFactor
    rw [unitPhysical_field_evenY S.u₀_reflected S i right north c d x y]
    have H:(unitPhysicalChart S i true right north c d (x,-y)).1=
        (unitPhysicalChart S i true right north c d (x,y)).1:=by
      rw [unitPhysicalChart_coords,unitPhysicalChart_coords]
    rw [H]
  · unfold unitPhysicalAxialFactor
    simp only [ite_true,sineRatio_even,unitPhysical_field_evenY S.v₀_reflected S i right north c d x y]

private theorem even_log_rateX {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y))(x y:ℝ)(hp:0<f (x,y))(k:Fin 2):
    orbD k (fun p=>Real.log (f p)) (-x,y)=
      (if k=0 then -1 else 1)*orbD k (fun p=>Real.log (f p)) (x,y):=by
  have hp':0<f (-x,y):=he x y ▸ hp
  rw [orbD_log_at (hf.differentiable (by simp) _) hp'.ne',
    orbD_log_at (hf.differentiable (by simp) _) hp.ne',
    orbD_signX hf 1 (fun x y=>by rw [he,one_mul]),he]
  fin_cases k <;> simp [div_eq_mul_inv]

private theorem even_log_rateY {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (he:∀x y,f (x,-y)=f (x,y))(x y:ℝ)(hp:0<f (x,y))(k:Fin 2):
    orbD k (fun p=>Real.log (f p)) (x,-y)=
      (if k=1 then -1 else 1)*orbD k (fun p=>Real.log (f p)) (x,y):=by
  have hp':0<f (x,-y):=he x y ▸ hp
  rw [orbD_log_at (hf.differentiable (by simp) _) hp'.ne',
    orbD_log_at (hf.differentiable (by simp) _) hp.ne',
    orbD_signY hf 1 (fun x y=>by rw [he,one_mul]),he]
  fin_cases k <;> simp [div_eq_mul_inv]

private theorem conformal_lap_evenX {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (he:∀x y,f (-x,y)=f (x,y))(x y:ℝ):
    conformalLaplacian 1 f (-x,y)=conformalLaplacian 1 f (x,y):=by
  have H0(a b:ℝ):orbD 0 f (-a,b)=(-1)*orbD 0 f (a,b):=by
    simpa using orbD_signX hf 1 (fun x y=>by rw [he,one_mul]) 0 a b
  have H1(a b:ℝ):orbD 1 f (-a,b)=1*orbD 1 f (a,b):=by
    simpa using orbD_signX hf 1 (fun x y=>by rw [he,one_mul]) 1 a b
  have H00:=orbD_signX (orbD_smooth hf 0) (-1) H0 0 x y
  have H11:=orbD_signX (orbD_smooth hf 1) 1 H1 1 x y
  simp only [conformalLaplacian,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  rw [H00,H11]
  norm_num

private theorem conformal_lap_evenY {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (he:∀x y,f (x,-y)=f (x,y))(x y:ℝ):
    conformalLaplacian 1 f (x,-y)=conformalLaplacian 1 f (x,y):=by
  have H0(a b:ℝ):orbD 0 f (a,-b)=1*orbD 0 f (a,b):=by
    simpa using orbD_signY hf 1 (fun x y=>by rw [he,one_mul]) 0 a b
  have H1(a b:ℝ):orbD 1 f (a,-b)=(-1)*orbD 1 f (a,b):=by
    simpa using orbD_signY hf 1 (fun x y=>by rw [he,one_mul]) 1 a b
  have H00:=orbD_signY (orbD_smooth hf 0) 1 H0 0 x y
  have H11:=orbD_signY (orbD_smooth hf 1) (-1) H1 1 x y
  simp only [conformalLaplacian,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  rw [H00,H11]
  norm_num

/-- Literal physical scalar source, with no radial cutoff or
assigned quotient value beyond ordinary totalized division. -/
def unitPhysicalSignedSigmaSource (S:Space)(T:GlobalTwist S)(i j right north:Bool)
    (c d:ℝ)(p:OrbitPlane):ℝ:=
  let A:=unitPhysicalChart S i j right north c d
  let v:=unitPhysicalVLog S i j right north c d
  let ell:=unitPhysicalLambdaLog S i j right north c d
  twistEnergy S T (A p)+conformalDot 1 ell v p+
    (if i then orbD 0 v p/p.1 else 0)+(if j then orbD 1 ell p/p.2 else 0)

private theorem unitPhysical_signed_source_evenX (S:Space)(T:GlobalTwist S)
    (j right north:Bool)(c d x y:ℝ)
    (hL:0<unitPhysicalLapseFactor S true j right north c d (x,y))
    (hV:0<unitPhysicalAxialFactor S true j right north c d (x,y)):
    unitPhysicalSignedSigmaSource S T true j right north c d (-x,y)=
      unitPhysicalSignedSigmaSource S T true j right north c d (x,y):=by
  let A:=unitPhysicalChart S true j right north c d
  let v:=unitPhysicalVLog S true j right north c d
  let ell:=unitPhysicalLambdaLog S true j right north c d
  have hLx(k:Fin 2):orbD k ell (-x,y)=(if k=0 then -1 else 1)*orbD k ell (x,y):=
    even_log_rateX (unitPhysicalLapseFactor_smooth S true j right north c d)
      (fun x y=>(unitPhysical_signed_factors_evenX S j right north c d x y).1) x y hL k
  have hVx(k:Fin 2):orbD k v (-x,y)=(if k=0 then -1 else 1)*orbD k v (x,y):=
    even_log_rateX (unitPhysicalAxialFactor_smooth S true j right north c d)
      (fun x y=>(unitPhysical_signed_factors_evenX S j right north c d x y).2) x y hV k
  have hT:=unitPhysical_field_evenX (actual_twistEnergy_even_reflected S T) S j right north c d x y
  change twistEnergy S T (A (-x,y))+conformalDot 1 ell v (-x,y)+
    (if true then orbD 0 v (-x,y)/(-x) else 0)+(if j then orbD 1 ell (-x,y)/y else 0)=_
  change _=twistEnergy S T (A (x,y))+conformalDot 1 ell v (x,y)+
    (if true then orbD 0 v (x,y)/x else 0)+(if j then orbD 1 ell (x,y)/y else 0)
  rw [show twistEnergy S T (A (-x,y))=twistEnergy S T (A (x,y)) from hT]
  simp only [conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  rw [hLx 0,hLx 1,hVx 0,hVx 1]
  cases j <;> simp [neg_div_neg_eq]

private theorem unitPhysical_signed_source_evenY (S:Space)(T:GlobalTwist S)
    (i right north:Bool)(c d x y:ℝ)
    (hL:0<unitPhysicalLapseFactor S i true right north c d (x,y))
    (hV:0<unitPhysicalAxialFactor S i true right north c d (x,y)):
    unitPhysicalSignedSigmaSource S T i true right north c d (x,-y)=
      unitPhysicalSignedSigmaSource S T i true right north c d (x,y):=by
  let A:=unitPhysicalChart S i true right north c d
  let v:=unitPhysicalVLog S i true right north c d
  let ell:=unitPhysicalLambdaLog S i true right north c d
  have hLy(k:Fin 2):orbD k ell (x,-y)=(if k=1 then -1 else 1)*orbD k ell (x,y):=
    even_log_rateY (unitPhysicalLapseFactor_smooth S i true right north c d)
      (fun x y=>(unitPhysical_signed_factors_evenY S i right north c d x y).1) x y hL k
  have hVy(k:Fin 2):orbD k v (x,-y)=(if k=1 then -1 else 1)*orbD k v (x,y):=
    even_log_rateY (unitPhysicalAxialFactor_smooth S i true right north c d)
      (fun x y=>(unitPhysical_signed_factors_evenY S i right north c d x y).2) x y hV k
  have hT:=unitPhysical_field_evenY (actual_twistEnergy_even_reflected S T) S i right north c d x y
  change twistEnergy S T (A (x,-y))+conformalDot 1 ell v (x,-y)+
    (if i then orbD 0 v (x,-y)/x else 0)+(if true then orbD 1 ell (x,-y)/(-y) else 0)=_
  change _=twistEnergy S T (A (x,y))+conformalDot 1 ell v (x,y)+
    (if i then orbD 0 v (x,y)/x else 0)+(if true then orbD 1 ell (x,y)/y else 0)
  rw [show twistEnergy S T (A (x,-y))=twistEnergy S T (A (x,y)) from hT]
  simp only [conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  rw [hLy 0,hLy 1,hVy 0,hVy 1]
  cases i <;> simp [neg_div_neg_eq]

/-- Actual signed conformal PDE off the active coordinate axes. -/
theorem unitPhysical_signed_conformal_equation (S:Space)(T:GlobalTwist S)
    (i j right north:Bool)(c d:ℝ){R:ℝ}
    (hm:UnitPhysicalSignedMargins S i j c d R){p:OrbitPlane}
    (hp:p∈unitPhysicalSignedBox R)(hx:i=true→p.1≠0)(hy:j=true→p.2≠0):
    conformalLaplacian 1 (S.a∘unitPhysicalChart S i j right north c d) p=
      unitPhysicalSignedSigmaSource S T i j right north c d p:=by
  let u:=S.a∘unitPhysicalChart S i j right north c d
  let F:=unitPhysicalSignedSigmaSource S T i j right north c d
  have hpos(x:OrbitPlane)(hxB:x∈unitPhysicalSignedBox R)(hx1:i=true→0<x.1)
      (hy1:j=true→0<x.2):conformalLaplacian 1 u x=F x:=by
    have hA:=unitPhysical_signed_positive_exterior S i j right north c d hm hxB hx1 hy1
    have E:=unitPhysical_conformal_equation S T i j right north c d hA hx1 hy1
    unfold u F unitPhysicalSignedSigmaSource
    dsimp only at E ⊢
    rw [E]
    cases i <;> cases j <;> simp [flatRadialCoefficientX,flatRadialCoefficientY,div_eq_mul_inv,mul_comm]
  have hu:ContDiff ℝ ∞ u:=S.a_smooth.comp (unitPhysicalChart_smooth S i j right north c d)
  have hY(x:OrbitPlane)(hxB:x∈unitPhysicalSignedBox R)(hx1:i=true→0<x.1)
      (hy0:j=true→x.2≠0):conformalLaplacian 1 u x=F x:=by
    by_cases hy1:j=true→0<x.2
    · exact hpos x hxB hx1 hy1
    have hj:j=true:=by cases j <;> simp_all
    subst j
    have hyneg:x.2<0:=lt_of_le_of_ne (by simpa using hy1) (hy0 rfl)
    let y:OrbitPlane:=(x.1,-x.2)
    have hyB:y∈unitPhysicalSignedBox R:=by
      have hyx:=hxB.2
      exact ⟨hxB.1,⟨by dsimp [y];linarith [hyx.2],by dsimp [y];linarith [hyx.1]⟩⟩
    have hFy:=unitPhysical_signed_factor_pos S i true right north c d hm hyB
    have E:=hpos y hyB hx1 (fun _=>by dsimp [y];linarith)
    have hLap:=conformal_lap_evenY hu (fun a b=>unitPhysical_field_evenY S.a_reflected S i right north c d a b) x.1 (-x.2)
    have hSrc:=unitPhysical_signed_source_evenY S T i right north c d x.1 (-x.2) hFy.1 hFy.2
    rw [neg_neg] at hLap hSrc
    change conformalLaplacian 1 u x=F x
    change conformalLaplacian 1 u x=conformalLaplacian 1 u y at hLap
    change F x=F y at hSrc
    rw [hLap,hSrc]
    exact E
  by_cases hx1:i=true→0<p.1
  · exact hY p hp hx1 hy
  have hi:i=true:=by cases i <;> simp_all
  subst i
  have hxneg:p.1<0:=lt_of_le_of_ne (by simpa using hx1) (hx rfl)
  let q:OrbitPlane:=(-p.1,p.2)
  have hqB:q∈unitPhysicalSignedBox R:=by
    have hpx:=hp.1
    exact ⟨⟨by dsimp [q];linarith [hpx.2],by dsimp [q];linarith [hpx.1]⟩,hp.2⟩
  have hFq:=unitPhysical_signed_factor_pos S true j right north c d hm hqB
  have E:=hY q hqB (fun _=>by dsimp [q];linarith) hy
  have hLap:=conformal_lap_evenX hu (fun a b=>unitPhysical_field_evenX S.a_reflected S j right north c d a b) (-p.1) p.2
  have hSrc:=unitPhysical_signed_source_evenX S T j right north c d (-p.1) p.2 hFq.1 hFq.2
  rw [neg_neg] at hLap hSrc
  change conformalLaplacian 1 u p=F p
  change conformalLaplacian 1 u p=conformalLaplacian 1 u q at hLap
  change F p=F q at hSrc
  rw [hLap,hSrc]
  exact E

theorem unitPhysical_signed_logV_normal_zero (S:Space)(j right north:Bool)(c d:ℝ)
    {y:ℝ}(hV:0<unitPhysicalAxialFactor S true j right north c d (0,y)):
    orbD 0 (unitPhysicalVLog S true j right north c d) (0,y)=0:=by
  have H:=even_log_rateX (unitPhysicalAxialFactor_smooth S true j right north c d)
    (fun x y=>(unitPhysical_signed_factors_evenX S j right north c d x y).2) 0 y hV 0
  change orbD 0 (unitPhysicalVLog S true j right north c d) (-0,y)=
    (if (0:Fin 2)=0 then -1 else 1)*orbD 0 (unitPhysicalVLog S true j right north c d) (0,y) at H
  simp only [neg_zero,ite_true] at H
  linarith

theorem unitPhysical_signed_logLambda_normal_zero (S:Space)(i right north:Bool)(c d:ℝ)
    {x:ℝ}(hL:0<unitPhysicalLapseFactor S i true right north c d (x,0)):
    orbD 1 (unitPhysicalLambdaLog S i true right north c d) (x,0)=0:=by
  have H:=even_log_rateY (unitPhysicalLapseFactor_smooth S i true right north c d)
    (fun x y=>(unitPhysical_signed_factors_evenY S i right north c d x y).1) x 0 hL 1
  change orbD 1 (unitPhysicalLambdaLog S i true right north c d) (x,-0)=
    (if (1:Fin 2)=1 then -1 else 1)*orbD 1 (unitPhysicalLambdaLog S i true right north c d) (x,0) at H
  simp only [neg_zero,ite_true] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
