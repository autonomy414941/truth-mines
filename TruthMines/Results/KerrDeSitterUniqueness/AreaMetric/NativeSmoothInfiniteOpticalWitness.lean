/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeCompactOpticalEndpoint
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeInfiniteStripOpticalFamily
import Mathlib.Tactic

/-! # Literal smooth native optical family on the infinite strip

This is the genuine compact optical normal-flow construction with
its compatible torsion-free connection and actual maximal-geodesic
representation retained. The original regular meridian and the
optical factor are assumed smooth on their admitted domains; no
minimization or product continuation is asserted. -/

@[expose] public noncomputable section
open Bundle Set Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "TB" => TangentBundle I₂ Plane
local notation "Ω∞" => (Set.prod (univ:Set ℝ) (Ioo (0:ℝ) Real.pi))
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- The smooth-native realization of the original local optical
family, with the actual connection and initial normal exposed. -/
theorem exists_smooth_infiniteStrip_native_optical_family {b:Plane→ℝ}
    (bs:ContDiff ℝ ∞ b)
    (even0:∀x y:ℝ,b (x,-y)=b (x,y))
    (evenπ:∀x y:ℝ,b (x,2*Real.pi-y)=b (x,y))
    {β:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)(Jsub:Icc (0:ℝ) 1⊆J)
    (hβ:ContDiffOn ℝ ∞ β J)(nonzero:∀s∈Icc 0 1,deriv β s≠0)
    (inner:MapsTo β (Ioo 0 1) Ω∞)
    (β0:(β 0).2=0)(β1:(β 1).2=Real.pi)
    (dx0:(deriv β 0).1=0)(dy0:0<(deriv β 0).2)
    (dx1:(deriv β 1).1=0)(dy1:0<(deriv β 1).2)
    {σ:ℝ}(sign:σ^2=1):
    ∃(D:CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type))
      (hr:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U)
      (U:Set ℝ)(δ:ℝ),
      (conformalRiemannianMetric (μ:=1) (by norm_num) b bs).Compatible D∧D.torsion=0∧
      IsOpen U∧Icc (0:ℝ) 1⊆U∧U⊆J∧
      ContDiffOn ℝ ∞ β U∧ContDiffOn ℝ ∞ (opticalNormalVelocity 1 σ b β) U∧
      0<δ∧
      let n:=opticalNormalVelocity 1 σ b β
      let φ:=geodesicNormalFamily D hr β n
      U×ˢIoo (-δ) δ⊆geodesicFamilyDomain D hr β n∧
      ContDiffOn ℝ ∞ φ (U×ˢIoo (-δ) δ)∧
      (∀z∈U×ˢIoo (-δ) δ,
        z.2∈geodesicTimeDomain D hr (planeTangent (β z.1) (n z.1))∧
        φ z=maximalGeodesic D hr (planeTangent (β z.1) (n z.1)) z.2)∧
      InfiniteStripOpticalFamily b β φ δ∧
      ∀s∈Icc 0 1,planeD 1 φ (s,0)=n s := by
  let μ:ℝ:=1
  have hm:μ≠0:=by norm_num [μ]
  obtain ⟨J₀,J₀o,J₀sub,J₀J,Bs,Ns,init⟩:=
    smooth_optical_normal_initial_data hm sign bs Jo Jsub hβ nonzero
  let n:=opticalNormalVelocity μ σ b β
  let g:=conformalRiemannianMetric hm b bs
  obtain ⟨D,hmD,htD⟩:=AtlasConnection.existsCompatibleTorsionFree g
  have hr:=g.compatible_torsionFree_smooth D hmD htD
  have hzero:∀s∈Icc (0:ℝ) 1,(0:ℝ)∈geodesicTimeDomain D hr (planeTangent (β s) (n s)):=
    fun s _=>geodesicTimeDomain_zero D hr (planeTangent (β s) (n s))
  have H:=smooth_geodesic_family_near_time D hr J₀o J₀sub Bs Ns 0 hzero
  unfold NativeGeodesicFamilyAtTime at H
  obtain ⟨U,ε,Uo,Usub,UJ,ε0,sub,φSmooth,allrad⟩:=H
  simp only [zero_sub,zero_add] at sub φSmooth allrad
  let φ:=geodesicNormalFamily D hr β n
  have φs:ContDiffOn ℝ 3 φ (U×ˢIoo (-ε) ε):=φSmooth.of_le (by simp)
  let I:=Ioo (-ε) ε
  let W:=U×ˢI
  have Wo:IsOpen W:=Uo.prod isOpen_Ioo
  have zI:(0:ℝ)∈I:=⟨neg_lt_zero.mpr ε0,ε0⟩
  have Freg(z:Plane)(hz:z∈W):ContDiffAt ℝ 3 φ z:=φs.contDiffAt (Wo.mem_nhds hz)
  have F2(z:Plane)(hz:z∈W):ContDiffAt ℝ 2 φ z:=(Freg z hz).of_le (by norm_num)
  let gam:=fun s=>maximalGeodesic D hr (planeTangent (β s) (n s))
  have radial(s t:ℝ)(hs:s∈U)(ht:t∈I):
      t∈geodesicTimeDomain D hr (planeTangent (β s) (n s))∧φ (s,t)=gam s t:=
    family_radial D hr β n (z:=(s,t)) (sub ⟨hs,ht⟩)
  have initial(s:ℝ)(hs:s∈U):φ (s,0)=β s:=by
    change exponentialPlane D hr (β s,(0:ℝ)•n s)=β s
    rw [zero_smul];exact (exponentialPlane_zero D hr (β s)).2
  have initS(s:ℝ)(hs:s∈U):planeD 0 φ (s,0)=deriv β s:=by
    have E:(fun t=>φ (t,0))=ᶠ[𝓝 s] β:=
      (show ∀ᶠ t in 𝓝 s,t∈U from Uo.mem_nhds hs).mono initial
    have D:=planeD_space_section ((F2 (s,0) ⟨hs,zI⟩).differentiableAt (by norm_num))
    exact (D.congr_of_eventuallyEq E.symm).deriv.symm
  have dEq(s t:ℝ)(hs:s∈U)(ht:t∈I):deriv (gam s) t=planeD 1 φ (s,t):=by
    have E:gam s=ᶠ[𝓝 t] fun u=>φ (s,u):=
      (show ∀ᶠ u in 𝓝 t,u∈I from isOpen_Ioo.mem_nhds ht).mono fun u hu=>(radial s u hs hu).2.symm
    exact ((planeD_time_section ((F2 (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).congr_of_eventuallyEq E).deriv
  have initV(s:ℝ)(hs:s∈U):planeD 1 φ (s,0)=n s:=by
    rw [←dEq s 0 hs zI]
    have ineq:=maximalGeodesic_initial D hr (planeTangent (β s) (n s))
    have vel:=congrArg (fun u:TB=>(u.2:Plane)) ineq
    change (curveVelocity (I:=I₂) (gam s) 0:Plane)=n s at vel
    unfold curveVelocity at vel
    rw [mfderiv_eq_fderiv] at vel
    change fderiv ℝ (gam s) 0 1=n s at vel
    rwa [fderiv_apply_one_eq_deriv] at vel
  have acc(z:Plane)(hz:z∈W):planeD 1 (planeD 1 φ) z=
      conformalAcceleration μ b (φ z) (planeD 1 φ z):=by
    let s:=z.1
    let t:=z.2
    have r:=radial s t hz.1 hz.2
    have A:=native_conformal_geodesic_acceleration hm b bs D hmD htD
      (maximalGeodesic_spec D hr (planeTangent (β s) (n s))).1 r.1
    change HasDerivAt (deriv (gam s)) (conformalAcceleration μ b (gam s t) (deriv (gam s) t)) t at A
    have E:deriv (gam s)=ᶠ[𝓝 t] fun u=>planeD 1 φ (s,u):=
      (show ∀ᶠ u in 𝓝 t,u∈I from isOpen_Ioo.mem_nhds hz.2).mono fun u hu=>dEq s u hz.1 hu
    have V:=planeD_time_section
      ((planeD_regular (F2 (s,t) hz) 1).differentiableAt (by norm_num))
    have T:=V.congr_of_eventuallyEq E
    rw [←r.2,dEq s t hz.1 hz.2] at A
    exact T.unique A
  let E:=fun z:Plane=>conformalAreaPair μ b (φ z) (planeD 1 φ z) (planeD 1 φ z)
  have Ed(z:Plane)(hz:z∈W):DifferentiableAt ℝ E z:=by
    have d:=((planeD_regular (F2 z hz) 1).differentiableAt (by norm_num))
    have f:ContDiffAt ℝ 1 (fun w=>b (φ w)) z:=
      (bs.contDiffAt.of_le (by simp)).comp z ((Freg z hz).of_le (by norm_num))
    have h: DifferentiableAt ℝ
        (fun w=>Real.exp (2*b (φ w))*(μ^2*(planeD 1 φ w).1*(planeD 1 φ w).1+(planeD 1 φ w).2*(planeD 1 φ w).2)) z:=
      ((f.differentiableAt (by norm_num)).const_mul 2).exp.mul
        (((d.fst.const_mul (μ^2)).mul d.fst).add (d.snd.mul d.snd))
    change DifferentiableAt ℝ (fun w=>conformalAreaPair μ b (φ w) (planeD 1 φ w) (planeD 1 φ w)) z
    convert h using 1
    funext w
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  have Ec(z:Plane)(hz:z∈W):orbitD 1 E z=0:=
    optical_time_energy_derivative hm (F2 z hz) (bs.differentiable (by simp) _) (acc z hz)
  have unit(z:Plane)(hz:z∈W):E z=1:=by
    let s:=z.1
    let t:=z.2
    have Dd(u:ℝ)(hu:u∈I):HasDerivAt (fun u=>E (s,u)) 0 u:=by
      rw [←Ec (s,u) ⟨hz.1,hu⟩]
      exact orbitD_time_section (Ed (s,u) ⟨hz.1,hu⟩)
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=I) (C:=0) (f:=fun u=>E (s,u))
      (fun u hu=>(Dd u hu).differentiableAt)
      (fun u hu=>by rw [(Dd u hu).deriv,norm_zero])
      (convex_Ioo _ _) zI hz.2
    have Q:E (s,t)=E (s,0):=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
    change E (s,t)=1
    rw [Q]
    change conformalAreaPair μ b (φ (s,0)) (planeD 1 φ (s,0)) (planeD 1 φ (s,0))=1
    rw [initial s hz.1,initV s hz.1]
    exact (init s (UJ hz.1)).1
  let P:=fun z:Plane=>conformalAreaPair μ b (φ z) (planeD 0 φ z) (planeD 1 φ z)
  have Pd(z:Plane)(hz:z∈W):DifferentiableAt ℝ P z:=by
    have dS:=(planeD_regular (F2 z hz) 0).differentiableAt (by norm_num)
    have dV:=(planeD_regular (F2 z hz) 1).differentiableAt (by norm_num)
    have f:ContDiffAt ℝ 1 (fun w=>b (φ w)) z:=
      (bs.contDiffAt.of_le (by simp)).comp z ((Freg z hz).of_le (by norm_num))
    have H:=((f.differentiableAt (by norm_num)).const_mul 2).exp.mul
      (((dS.fst.const_mul (μ^2)).mul dV.fst).add (dS.snd.mul dV.snd))
    change DifferentiableAt ℝ (fun w=>conformalAreaPair μ b (φ w) (planeD 0 φ w) (planeD 1 φ w)) z
    convert H using 1
    funext w
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
    rfl
  have Pc(z:Plane)(hz:z∈W):orbitD 1 P z=0:=by
    have H:=geodesic_family_cross_pair hm (F2 z hz) (bs.differentiable (by simp) _) (acc z hz)
    change orbitD 1 P z=(1/2)*orbitD 0 E z at H
    have E0:E=ᶠ[𝓝 z] fun _=> (1:ℝ):=
      (show ∀ᶠ w in 𝓝 z,w∈W from Wo.mem_nhds hz).mono unit
    have Q:orbitD 0 E z=0:=by
      change directional (planarBasis 0) E z=0
      rw [directional_congr _ E0,directional_const]
    rw [H,Q,mul_zero]
  have orth(z:Plane)(hz:z∈W):P z=0:=by
    let s:=z.1
    let t:=z.2
    have Dd(u:ℝ)(hu:u∈I):HasDerivAt (fun u=>P (s,u)) 0 u:=by
      rw [←Pc (s,u) ⟨hz.1,hu⟩]
      exact orbitD_time_section (Pd (s,u) ⟨hz.1,hu⟩)
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=I) (C:=0) (f:=fun u=>P (s,u))
      (fun u hu=>(Dd u hu).differentiableAt)
      (fun u hu=>by rw [(Dd u hu).deriv,norm_zero])
      (convex_Ioo _ _) zI hz.2
    have Q:P (s,t)=P (s,0):=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
    change P (s,t)=0
    rw [Q]
    change conformalAreaPair μ b (φ (s,0)) (planeD 0 φ (s,0)) (planeD 1 φ (s,0))=0
    rw [initial s hz.1,initS s hz.1,initV s hz.1]
    exact (init s (UJ hz.1)).2
  have initAll(s:ℝ)(hs:s∈U):
      φ (s,0)=β s∧planeD 0 φ (s,0)=deriv β s∧planeD 1 φ (s,0)=n s:=
    ⟨initial s hs,initS s hs,initV s hs⟩
  have e0:(fun p:Plane=>b (p.1,2*0-p.2))=ᶠ[𝓝 (β 0)] b:=
    Eventually.of_forall fun p=>by simpa using even0 p.1 p.2
  have e1:(fun p:Plane=>b (p.1,2*Real.pi-p.2))=ᶠ[𝓝 (β 1)] b:=
    Eventually.of_forall fun p=>evenπ p.1 p.2
  obtain ⟨δ,d0,dε,edges,closed,principal,_,nzφ⟩:=
    shrink_optical_infinite_strip ε0 bs Uo Usub isOpen_univ
      (fun _ _=>mem_univ _) inner β0 β1 e0 e1 dx0 dy0 dx1 dy1 nonzero
      φs initAll acc
  have short:U×ˢIoo (-δ) δ⊆W:=fun z hz=>
    ⟨hz.1,⟨(neg_le_neg dε).trans_lt hz.2.1,hz.2.2.trans_le dε⟩⟩
  have compactShort:Icc (0:ℝ) 1×ˢIoo (-δ) δ⊆W:=fun z hz=>short ⟨Usub hz.1,hz.2⟩
  have family:InfiniteStripOpticalFamily b β φ δ:=
    ⟨d0,fun z hz=>Freg z (compactShort hz),closed,principal,edges,nzφ,
      fun s hs=>⟨initial s (Usub hs),initS s (Usub hs)⟩,
      fun z hz=>unit z (compactShort hz),fun z hz=>orth z (compactShort hz),
      fun z hz=>acc z (compactShort hz)⟩
  exact ⟨D,hr,U,δ,hmD,htD,Uo,Usub,UJ.trans J₀J,Bs.mono UJ,Ns.mono UJ,d0,
    short.trans sub,φSmooth.mono short,fun z hz=>allrad z (short hz),family,
    fun s hs=>initV s (Usub hs)⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
