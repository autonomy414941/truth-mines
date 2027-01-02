module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalNormalInitial
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WavefrontTurning
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Native compact optical normal flow with preserved Gauss pairing

The initial field is the actual optical unit normal. Use the
native Levi-Civita connection and its genuine maximal affine
geodesics to construct a common short flow. The coordinate
velocity and acceleration come from that same connection; the
unit-speed and cross-pairing identities follow from their actual
derivatives, with no prescribed smooth wave-front. -/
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

theorem planeD_time_section {f:Plane→Plane}{s t:ℝ}(hf:DifferentiableAt ℝ f (s,t)):
    HasDerivAt (fun u:ℝ=>f (s,u)) (planeD 1 f (s,t)) t := by
  have D:HasDerivAt (fun u:ℝ=>(s,u)) (planarBasis 1) t:=
    HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  rw [planeD_eq_fderiv 1 hf]
  exact hf.hasFDerivAt.comp_hasDerivAt t D

theorem planeD_space_section {f:Plane→Plane}{s t:ℝ}(hf:DifferentiableAt ℝ f (s,t)):
    HasDerivAt (fun u:ℝ=>f (u,t)) (planeD 0 f (s,t)) s := by
  have D:HasDerivAt (fun u:ℝ=>(u,t)) (planarBasis 0) s:=
    HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t)
  rw [planeD_eq_fderiv 0 hf]
  exact hf.hasFDerivAt.comp_hasDerivAt s D

theorem orbitD_time_section {f:Plane→ℝ}{s t:ℝ}(hf:DifferentiableAt ℝ f (s,t)):
    HasDerivAt (fun u:ℝ=>f (s,u)) (orbitD 1 f (s,t)) t := by
  have D:HasDerivAt (fun u:ℝ=>(s,u)) (planarBasis 1) t:=
    HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  exact hf.hasFDerivAt.comp_hasDerivAt t D

theorem optical_time_energy_derivative {μ:ℝ}(hm:μ≠0){b:Plane→ℝ}{φ:Plane→Plane}{z:Plane}
    (reg:ContDiffAt ℝ 2 φ z)(db:DifferentiableAt ℝ b (φ z))
    (acc:planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z)):
    orbitD 1 (fun z=>conformalAreaPair μ b (φ z) (planeD 1 φ z) (planeD 1 φ z)) z=0 := by
  let v:=planeD 1 φ z
  let p:=φ z
  have dV:=(planeD_regular reg 1).differentiableAt (by norm_num)
  rw [direction_flow_pair μ 1 (reg.differentiableAt (by norm_num)) db dV dV,acc]
  have dir:directional v b p=v.1*orbitD 0 b p+v.2*orbitD 1 b p:=by
    unfold directional
    conv_lhs=>rw [show v=v.1•planarBasis 0+v.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul]
    rfl
  change Real.exp (2*b p)*(2*directional v b p*flatPair μ v v+
    flatPair μ (conformalAcceleration μ b p v) v+flatPair μ v (conformalAcceleration μ b p v))=0
  unfold conformalAcceleration flatPair
  rw [dir]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp [hm]
  ring

theorem true_compact_optical_family {μ σ:ℝ}(hm:μ≠0)(sign:σ^2=1){b:Plane→ℝ}
    (bs:ContDiff ℝ ∞ b){β:ℝ→Plane}
    (reg:∀s∈Icc 0 1,ContDiffAt ℝ ∞ β s)(nonzero:∀s∈Icc 0 1,deriv β s≠0):
    ∃(U:Set ℝ)(ε:ℝ)(φ:Plane→Plane),IsOpen U∧Icc 0 1⊆U∧0<ε∧
      ContDiffOn ℝ 3 φ (U×ˢIoo (-ε) ε)∧
      (∀s∈U,φ (s,0)=β s∧planeD 0 φ (s,0)=deriv β s∧
        planeD 1 φ (s,0)=opticalNormalVelocity μ σ b β s)∧
      ∀z∈U×ˢIoo (-ε) ε,
        planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z)∧
        conformalAreaPair μ b (φ z) (planeD 1 φ z) (planeD 1 φ z)=1∧
        conformalAreaPair μ b (φ z) (planeD 0 φ z) (planeD 1 φ z)=0 := by
  obtain ⟨J,Jo,Jsub,Bs,Ns,init⟩:=compact_normal_initial_data hm sign bs reg nonzero
  let n:=opticalNormalVelocity μ σ b β
  let g:=conformalRiemannianMetric hm b bs
  obtain ⟨D,hmD,htD⟩:=AtlasConnection.existsCompatibleTorsionFree g
  have hr:=g.compatible_torsionFree_smooth D hmD htD
  obtain ⟨U,ε,Uo,Usub,UJ,ε0,sub,φs⟩:=compact_normal_family D hr Jo Jsub Bs Ns
  let φ:=geodesicNormalFamily D hr β n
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
  exact ⟨U,ε,φ,Uo,Usub,ε0,φs,fun s hs=>⟨initial s hs,initS s hs,initV s hs⟩,
    fun z hz=>⟨acc z hz,unit z hz,orth z hz⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
