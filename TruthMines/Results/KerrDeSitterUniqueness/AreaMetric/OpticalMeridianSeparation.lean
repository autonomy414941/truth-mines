module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalProfileExtension
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalStripLength
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # All-angular-momentum optical meridian separation (Theorem 13)

Use the actual compact distance completion of the area metric. If a
short minimizing meridian avoided both horizon lengths, take the point
of the **entire** minimal locus maximizing (x+1)y(π−y). The native
shortest bridge through it has true smooth axis endpoints. Its compact
optical normal strip remains admissible, and Einstein focusing does
not increase its length. Choosing the sign of the optical normal
increases the test function, contradicting maximality. No analyticity,
chosen minimizing branch, cut-locus regularity, or small-spin
hypothesis occurs in the argument. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

def rodTest (p:Plane):ℝ:=(p.1+1)*p.2*(Real.pi-p.2)

def rodTestLinear (p v:Plane):ℝ:=
  p.2*(Real.pi-p.2)*v.1+(p.1+1)*(Real.pi-2*p.2)*v.2

theorem rodTest_derivative {γ:ℝ→Plane}{t:ℝ}{v:Plane}(D:HasDerivAt γ v t):
    HasDerivAt (fun t=>rodTest (γ t)) (rodTestLinear (γ t) v) t:=by
  have dx:HasDerivAt (fun t=>(γ t).1) v.1 t:=D.fst
  have dy:HasDerivAt (fun t=>(γ t).2) v.2 t:=D.snd
  convert ((dx.add_const 1).mul dy).mul (dy.const_sub Real.pi) using 1
  · rfl
  · simp only [rodTestLinear,Pi.mul_apply];ring

theorem rodTest_normal_nonzero {μ:ℝ}(hm:0<μ){p v:Plane}
    (py:p.2∈Ioo 0 Real.pi)(nz:v≠0)(tangent:rodTestLinear p v=0):
    rodTestLinear p (rotateTangent μ v)≠0:=by
  intro bad
  let a:=p.2*(Real.pi-p.2)
  let b:=(p.1+1)*(Real.pi-2*p.2)
  have a0:0<a:=mul_pos py.1 (sub_pos.mpr py.2)
  change a*v.1+b*v.2=0 at tangent
  change a*(-v.2/μ)+b*(μ*v.1)=0 at bad
  have B: -a*v.2+b*(μ^2*v.1)=0:=by
    field_simp [hm.ne'] at bad
    nlinarith only [bad]
  have Z:a*(v.2^2+μ^2*v.1^2)=0:=by
    calc _ = μ^2*v.1*(a*v.1+b*v.2)-v.2*(-a*v.2+b*(μ^2*v.1)) := by ring
         _ = 0 := by rw [tangent,B];ring
  have E:v.2^2+μ^2*v.1^2=0:=(mul_eq_zero.mp Z).resolve_left a0.ne'
  have P:(μ*v.1)^2+v.2^2=0:=by nlinarith only [E]
  have x:μ*v.1=0:=by nlinarith [sq_nonneg v.2,sq_nonneg (μ*v.1)]
  have y:v.2=0:=by nlinarith [sq_nonneg v.2,sq_nonneg (μ*v.1)]
  exact nz (Prod.ext ((mul_eq_zero.mp x).resolve_left hm.ne') y)

theorem collapsed_axis_zero {μ:ℝ}{F:Fields}{z₁ z₂:Plane}{y:ℝ}
    (ha:z₁∈Dπ)(hb:z₂∈Dπ)(ya:z₁.2=y)(yb:z₂.2=y)
    (axis:∀q∈Dπ,q.2=y→F.axial q=0):
    finiteAreaDistance μ F Dπ z₁ z₂=0:=by
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  let A:=Dπ∩{q:Plane|q.2=y}
  have a:z₁∈A:=⟨ha,ya⟩
  have b:z₂∈A:=⟨hb,yb⟩
  have V:∀q∈A,F.axial q=0:=fun q h=>axis q h.1 h.2
  have E:=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl V z₂ a
  have E':=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl V z₂ b
  rw [E',areaDistance_self hb,areaDistance_symm] at E
  unfold finiteAreaDistance
  rw [←E];rfl

private theorem parameter_jet {L:ℝ}(L0:0<L):
    let h:=fun t:ℝ=>(Real.sqrt L*Real.sin ((Real.pi/2)*t))^2
    ContDiff ℝ 2 h∧MapsTo h (Ioo 0 1) (Ioo 0 L)∧∀t∈Ioo 0 1,0<deriv h t:=by
  dsimp only
  let c:=Real.pi/2
  let h₀:=fun t:ℝ=>Real.sqrt L*Real.sin (c*t)
  let h₁:=fun t:ℝ=>Real.sqrt L*Real.cos (c*t)
  let h:=fun t:ℝ=>(h₀ t)^2
  have c0:0<c:=half_pos Real.pi_pos
  have r0:0<Real.sqrt L:=Real.sqrt_pos.2 L0
  have G(t:ℝ):L-h t=(h₁ t)^2:=by
    dsimp [h,h₀,h₁];simp only [mul_pow,Real.sq_sqrt L0.le]
    have E:=congrArg (fun z:ℝ=>L*z) (Real.sin_sq_add_cos_sq (c*t))
    nlinarith only [E]
  have h₀pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₀ t:=
    mul_pos r0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos c0 ht.1) (by
      have P:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;linarith only [P,Real.pi_pos]))
  have h₁pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₁ t:=
    mul_pos r0 (Real.cos_pos_of_mem_Ioo ⟨by have P:=mul_pos c0 ht.1;dsimp [c] at *;linarith only [P,Real.pi_pos],
      by have P:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;simpa using P⟩)
  refine ⟨(contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).pow 2,
    fun t ht=>⟨sq_pos_of_pos (h₀pos t ht),sub_pos.mp (by rw [G];exact sq_pos_of_pos (h₁pos t ht))⟩,?_⟩
  intro t ht
  have dh₀:HasDerivAt h₀ (Real.sqrt L*(Real.cos (c*t)*c)) t:=by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id t).const_mul c).sin).const_mul (Real.sqrt L))
  have dh:HasDerivAt h ((2:ℝ)*h₀ t*(Real.sqrt L*(Real.cos (c*t)*c))) t:=by
    convert dh₀.pow 2 using 1
    simp [h]
  change 0<deriv h t
  rw [dh.deriv]
  have C:0<Real.cos (c*t):=pos_of_mul_pos_right (h₁pos t ht) r0.le
  exact mul_pos (mul_pos (by norm_num) (h₀pos t ht)) (mul_pos r0 (mul_pos C c0))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- Theorem 13: for arbitrary smooth positive reflected horizon and axis
profiles satisfying the actual cosmological Einstein metric and its reduced
equations, the distance between the collapsed axes is at least the
smaller horizon meridian length. -/
theorem optical_meridian_separation {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ:ℝ}(hm:0<μ)(S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀q∈Ωπ,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (U:∀p:Plane,F.lapse p=Real.sin p.1*u p)(V:∀p:Plane,F.axial p=Real.sin p.2*v p)
    (A:F.conformal=a)
    (pos:∀p∈Dπ,0<u p∧0<v p)
    (ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y)):
    min (∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
        (∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y))≤
      finiteAreaDistance μ F Dπ (0,0) (0,Real.pi) := by
  let L:=finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)
  by_contra! short
  have u0:=reflected_profile_positive (fun p hp=>(pos p hp).1)
    (fun x y=>(ur x y).1) (fun x y=>(ur x y).2.1) (fun x y=>(ur x y).2.2.1) (fun x y=>(ur x y).2.2.2)
  have v0:=reflected_profile_positive (fun p hp=>(pos p hp).2)
    (fun x y=>(vr x y).1) (fun x y=>(vr x y).2.1) (fun x y=>(vr x y).2.2.1) (fun x y=>(vr x y).2.2.2)
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  let H:=fun p:Plane=>v p*Real.exp (a p)
  have Hs:Continuous H:=vs.continuous.mul (Real.continuous_exp.comp as.continuous)
  have H0(q:Plane):0<H q:=mul_pos (v0 q) (Real.exp_pos _)
  have W(q:Plane):completionDensity F q=Real.sin q.2*H q:=by rw [completionDensity,V,A];dsimp [H];ring
  have WC:Continuous (completionDensity F):=by rw [funext W];exact (Real.continuous_sin.comp continuous_snd).mul Hs
  obtain ⟨p₀,hp₀,minp⟩:=cp.exists_isMinOn ⟨_,aD⟩ Hs.continuousOn
  let C:ℝ:=(H p₀)⁻¹
  have C0:0<C:=inv_pos.mpr (H0 _)
  have density(p:Plane)(hp:p∈Dπ):Real.sin p.2≤C*|completionDensity F p|:=by
    have sine:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
    rw [W,abs_of_nonneg (mul_nonneg sine (H0 _).le)]
    have X:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (minp hp) sine) C0.le
    have E:C*(Real.sin p.2*H p₀)=Real.sin p.2:=by dsimp [C];field_simp [(H0 _).ne']
    rwa [E] at X
  have L0:0<L:=by
    have B:=height_calibration (μ:=μ) Real.pi_pos.le C0 WC density aD bD
    have E:2≤C*L:=by convert B using 1 <;> norm_num
    by_contra! F
    linarith only [E,mul_nonpos_of_nonneg_of_nonpos C0.le F]
  have edge0(q:Plane)(_ :q∈Dπ)(hq:q.2=0):F.axial q=0:=by rw [V,hq,Real.sin_zero,zero_mul]
  have edgeπ(q:Plane)(_ :q∈Dπ)(hq:q.2=Real.pi):F.axial q=0:=by rw [V,hq,Real.sin_pi,zero_mul]
  have zero(q:Plane)(hq:q∈Dπ)(hy:q.2=0):finiteAreaDistance μ F Dπ (0,0) q=0:=
    collapsed_axis_zero aD hq rfl hy edge0
  have top(q:Plane)(hq:q∈Dπ)(hy:q.2=Real.pi):finiteAreaDistance μ F Dπ (0,Real.pi) q=0:=
    collapsed_axis_zero bD hq rfl hy edgeπ
  obtain ⟨r,hr,r0,r1⟩:=exact_distance_split (μ:=μ) (F:=F) cv cp WC.continuousOn aD bD
    (s:=L/2) (half_pos L0).le (by linarith only [L0])
  have r1':finiteAreaDistance μ F Dπ (0,Real.pi) r=L-L/2:=by
    have H:finiteAreaDistance μ F Dπ (0,Real.pi) r=finiteAreaDistance μ F Dπ r (0,Real.pi):=by
      unfold finiteAreaDistance;rw [areaDistance_symm]
    rw [H]
    exact r1
  have rY:r.2∈Ioo 0 Real.pi:=by
    constructor
    · by_contra! bad
      have Z:=zero r hr (le_antisymm bad hr.2.1)
      linarith only [Z,r0,L0]
    · by_contra! bad
      have Z:=top r hr (le_antisymm hr.2.2 bad)
      linarith only [Z,r1',L0]
  let M:=minimalLocus μ F Dπ (0,0) (0,Real.pi)
  have rM:(⟨r,hr⟩:Dπ)∈M:=by change _ + _=L;rw [r0,r1'];ring
  have Mc:IsCompact M:=minimalLocus_compact cv cp WC.continuousOn aD bD
  have tc:Continuous rodTest:=((continuous_fst.add continuous_const).mul continuous_snd).mul (continuous_const.sub continuous_snd)
  obtain ⟨p,hp,pmax⟩:=Mc.exists_isMaxOn ⟨_,rM⟩ (tc.comp continuous_subtype_val).continuousOn
  have ψ0:0<rodTest p.val:=lt_of_lt_of_le
    (by unfold rodTest;exact mul_pos (mul_pos (by linarith only [hr.1.1]) rY.1) (sub_pos.mpr rY.2)) (pmax rM)
  have py:p.val.2∈Ioo 0 Real.pi:=by
    constructor
    · by_contra! no;have e:p.val.2=0:=le_antisymm no p.property.2.1
      simp [rodTest,e] at ψ0
    · by_contra! no;have e:p.val.2=Real.pi:=le_antisymm p.property.2.2 no
      simp [rodTest,e] at ψ0
  obtain ⟨_,β,bs,b0,b1,bimg,binner,bnz,dx0,dy0,dx1,dy1,⟨s,hs,hit⟩,len,γ,unit,reparam,gs,acc⟩:=
    native_short_smooth_meridian hm vs as V A (fun q hq=>(pos q hq).2)
      (fun x y=>(vr x y).1) (fun x y=>(ar x y).1) (fun x y=>(vr x y).2.1) (fun x y=>(ar x y).2.1)
      (fun x y=>(vr x y).2.2.1) (fun x y=>(ar x y).2.2.1) (fun x y=>(vr x y).2.2.2) (fun x y=>(ar x y).2.2.2)
      p hp py short
  have Bimg:MapsTo β (Icc 0 1) Dπ:=fun s hs=>⟨Ioo_subset_Icc_self (bimg hs).1,(bimg hs).2⟩
  have Bs(t:ℝ)(ht:t∈Icc 0 1):ContDiffAt ℝ 1 β t:=(bs t ht).of_le (by simp)
  have BM:=arc_in_minimalLocus cv cp WC.continuousOn aD bD Bimg Bs
    (zero _ (Bimg ⟨le_rfl,zero_le_one⟩) b0) (top _ (Bimg ⟨zero_le_one,le_rfl⟩) b1) len.le
  have maxβ:IsLocalMax (fun t=>rodTest (β t)) s:=by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [hit]
    exact pmax (BM t (Ioo_subset_Icc_self ht))
  have dβ:HasDerivAt β (deriv β s) s:=((Bs s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
  have T:rodTestLinear (β s) (deriv β s)=0:=(rodTest_derivative dβ).deriv.symm.trans maxβ.deriv_eq_zero
  have normalNZ:=rodTest_normal_nonzero hm (binner hs).2 (bnz s (Ioo_subset_Icc_self hs)) T
  let w:=rodTestLinear (β s) (rotateTangent μ (deriv β s))
  let σ:ℝ:=if 0<w then 1 else -1
  have sign:σ^2=1:=by dsimp [σ];split <;> norm_num
  have signw:0<σ*w:=by
    have wn:w≠0:=normalNZ
    by_cases h:0<w
    · simpa [σ,h] using h
    · have hn:w<0:=lt_of_le_of_ne (not_lt.mp h) wn
      simpa [σ,h] using neg_pos.mpr hn
  obtain ⟨b,O,bs',Oo,Oim,Osub,beq,be0,beπ,be⟩:=compact_optical_profile_extension us as U A u0
    (fun x y=>(ur x y).2.2.1) (fun x y=>(ar x y).2.2.1)
    (fun x y=>(ur x y).2.2.2) (fun x y=>(ar x y).2.2.2)
    (fun q hq=>(S.positive _ hq).2) (fun t ht=>(Bs t ht).continuousAt.continuousWithinAt) (fun t ht=>(bimg ht).1)
  obtain ⟨J,ε,φ,Jo,Jsub,ε0,φs,init,native⟩:=true_compact_optical_family hm.ne' sign bs' bs bnz
  obtain ⟨δ,δ0,δε,edge,img,inner,Oimg,regNZ⟩:=shrink_optical_rectangular_strip ε0 bs' be0 beπ Jo Jsub Oo Osub Oim binner
    b0 b1 dx0 dy0 dx1 dy1 bnz φs init (fun z hz=>(native z hz).1)
  let K:=Icc (0:ℝ) 1×ˢIoo (-δ) δ
  let I:=Ioo (0:ℝ) 1×ˢIoo (-δ) δ
  have δsub:K⊆J×ˢIoo (-ε) ε:=fun z hz=>⟨Jsub hz.1,⟨lt_of_le_of_lt (neg_le_neg δε) hz.2.1,hz.2.2.trans_le δε⟩⟩
  have reg(z:Plane)(hz:z∈K):ContDiffAt ℝ 3 φ z:=
    φs.contDiffAt ((Jo.prod isOpen_Ioo).mem_nhds (δsub hz))
  have sb:I⊆K:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have eq(z:Plane)(hz:z∈I):b=ᶠ[𝓝 (φ z)] fun q=>F.k q-Real.log (orbitRadius F q):=
    be _ ⟨Oimg (sb hz),inner hz⟩
  have z0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr δ0,δ0⟩
  have nat(z:Plane)(hz:z∈K):=native z (δsub hz)
  have initial(t:ℝ)(ht:t∈Icc 0 1):=init t (Jsub ht)
  let h:=fun t:ℝ=>(Real.sqrt L*Real.sin ((Real.pi/2)*t))^2
  obtain ⟨hreg,himg,hder⟩:=parameter_jet L0
  have initE(t:ℝ)(ht:t∈Ioo 0 1):orbitD 1 (squaredMeridianSpeed μ F φ) (t,0)=0:=by
    have EQ:β=ᶠ[𝓝 t] fun r=>γ (h r):=(show ∀ᶠ r in 𝓝 t,r∈Ioo 0 1 from isOpen_Ioo.mem_nhds ht).mono reparam
    obtain ⟨c₀,accβ⟩:=actual_reparameterized_geodesic_acceleration
      (hreg.contDiffAt) ((gs _ (himg ht)).of_le (by simp)) (hder t ht).ne' EQ (acc _ (himg ht))
    have H:(t,0)∈I:=⟨ht,z0⟩
    have kd:ContDiffAt ℝ 2 F.k (φ (t,0)):=by
      obtain ⟨p',ep,⟨P⟩⟩:=every _ (inner H)
      have o:=P.regular.isOpen.mem_nhds (inner H)
      exact (S.Areg.contDiffAt o).add ((S.Vreg.contDiffAt o).log (S.positive _ (inner H)).2.ne')
    have E:∀ᶠ w in 𝓝 ((t,0):Plane),flatPair μ (planeD 0 φ w) (planeD 1 φ w)=0:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds H] with w hw
      have H:= (nat w (sb hw)).2.2
      simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply] at H
      exact (mul_eq_zero.mp H).resolve_left (Real.exp_ne_zero _)
    exact initial_area_expansion_zero hm.ne' ((reg _ (sb H)).of_le (by norm_num)) (kd.differentiableAt (by norm_num))
      ((show ∀ᶠ u in 𝓝 t,u∈Ioo 0 1 from isOpen_Ioo.mem_nhds ht).mono fun u hu=> (initial u (Ioo_subset_Icc_self hu)).1 |> fun h=>⟨h,(initial u (Ioo_subset_Icc_self hu)).2.1⟩)
      E c₀ accβ
  have axis(t:ℝ)(ht:t∈Ioo (-δ) δ):F.axial (φ (0,t))=0∧F.axial (φ (1,t))=0:=
    ⟨edge0 _ (img ⟨⟨le_rfl,zero_le_one⟩,ht⟩) (edge t ht).1,edgeπ _ (img ⟨⟨zero_le_one,le_rfl⟩,ht⟩) (edge t ht).2⟩
  have all(t:ℝ)(ht:0≤t)(htδ:t<δ):rodTest (φ (s,t))≤rodTest p.val:=by
    have Tt:t∈Ioo (-δ) δ:=⟨(neg_lt_zero.mpr δ0).trans_le ht,htδ⟩
    have len' := optical_strip_length_nonincrease hm δ0 S shiftEq every WC.continuousOn reg Bs Bimg img inner regNZ axis eq nat
      (fun s hs=>⟨(initial s hs).1,(initial s hs).2.1⟩) initE t ht htδ
    have r(u:ℝ)(hu:u∈Icc 0 1):ContDiffAt ℝ 1 (fun u=>φ (u,t)) u:=
      ((reg _ ⟨hu,Tt⟩).of_le (by norm_num:(1:ℕ∞ω)≤3)).comp u (contDiffAt_id.prodMk contDiffAt_const)
    have H:=arc_in_minimalLocus cv cp WC.continuousOn aD bD (fun u hu=>img ⟨hu,Tt⟩) r
      (zero _ (img ⟨⟨le_rfl,zero_le_one⟩,Tt⟩) (edge t Tt).1)
      (top _ (img ⟨⟨zero_le_one,le_rfl⟩,Tt⟩) (edge t Tt).2) (len'.trans len.le)
    exact pmax (H s (Ioo_subset_Icc_self hs))
  have Dφ:=planeD_time_section ((reg _ ⟨Ioo_subset_Icc_self hs,z0⟩).differentiableAt (by norm_num))
  have Dψ:=rodTest_derivative Dφ
  have N:0<rodTestLinear (φ (s,0)) (planeD 1 φ (s,0)):=by
    rw [(initial s (Ioo_subset_Icc_self hs)).1,(initial s (Ioo_subset_Icc_self hs)).2.2]
    unfold opticalNormalVelocity rodTestLinear
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have P:0<Real.sqrt (conformalAreaPair μ b (β s) (deriv β s) (deriv β s)):=
      Real.sqrt_pos.2 (conformalAreaPair_positive hm.ne' _ _ _ (bnz s (Ioo_subset_Icc_self hs)))
    have E:rodTestLinear (β s) (rotateTangent μ (deriv β s))=w:=rfl
    have z:0<σ*w/Real.sqrt (conformalAreaPair μ b (β s) (deriv β s) (deriv β s)):=div_pos signw P
    unfold w rodTestLinear at z
    convert z using 1
    ring
  have Q:∀ᶠ t in 𝓝[>] (0:ℝ),rodTest (φ (s,0))<rodTest (φ (s,t)):=by
    filter_upwards [Dψ.tendsto_slope_zero_right.eventually (eventually_gt_nhds N),self_mem_nhdsWithin] with t ht t0
    simp only [zero_add,sub_zero,smul_eq_mul] at ht
    by_contra! no
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr t0.le) (sub_nonpos.mpr no))) ht
  have window:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 δ:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds δ0).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,Q'⟩:=(window.and Q).exists
  rw [(initial s (Ioo_subset_Icc_self hs)).1,hit] at Q'
  exact (not_lt.mpr (all t ht.1.le ht.2)) Q'

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
