module

public import TruthMines.VacuumTrappedSurfaces.LocalVacuumDevelopment
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Marked geometric uniqueness through smooth wave coordinates
-/
@[expose] public section
open Finset Set Filter
open scoped ContDiff Topology Manifold
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.HarmonicReduced
namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
noncomputable section
set_option autoImplicit false
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Vec4 × Vec4 × (Fin 4→Vec4)

def coordSource (h:Sym2Field4) : Source 4 := fun z=>∑ s:Fin 4, contractedGamma h z.1 s • z.2.2 s

private theorem smoothSource {h:Sym2Field4} {O:Set Vec4} (op:IsOpen O)
    (sm:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) O) (det:∀x∈O,(h x).det≠0) :
    ContDiffOn ℝ ∞ (coordSource h) {z:J | z.1∈O} := by
  have inv (a b:Fin 4) : ContDiffOn ℝ ∞ (fun z=>(h z)⁻¹ a b) O := fun x hx=>
    (contDiffAt_matrix_inv_entry4 (fun i j=>(sm i j).contDiffAt (op.mem_nhds hx)) (det x hx) a b).contDiffWithinAt
  have cg (s) : ContDiffOn ℝ ∞ (fun z=>contractedGamma h z s) O :=
    ContDiffOn.sum fun a _=>ContDiffOn.sum fun b _=>(inv a b).mul (contDiffOn_christoffel4 op sm det s a b)
  exact ContDiffOn.sum fun s _=>((cg s).comp contDiff_fst.contDiffOn (fun _ h=>h)).smul
    (show ContDiff ℝ ∞ (fun z:J=>z.2.2 s) by fun_prop).contDiffOn

private theorem initial_tangent {N:Set Vec4} {Ω:Set X} {φ:Vec4→Vec4}
    (oN:IsOpen N) (oΩ:IsOpen Ω) (sφ:ContDiffOn ℝ ∞ φ N)
    (ic:∀y∈Ω,initialSlice y∈N→φ (initialSlice y)=initialSlice y ∧ chartJet φ (initialSlice y) 0=basisVec4 0)
    {y:X} (hy:y∈Ω) (hz:initialSlice y∈N) : fderiv ℝ φ (initialSlice y)=ContinuousLinearMap.id ℝ Vec4 := by
  let D:=Ω∩initialSlice ⁻¹' N
  have oD:IsOpen D:=oΩ.inter (oN.preimage WaveEvolution.initialSlice_smooth.continuous)
  have agree : φ ∘ initialSlice =ᶠ[𝓝 y] (id:Vec4→Vec4) ∘ initialSlice :=
    Filter.mem_of_superset (oD.mem_nhds (show y∈D from ⟨hy,hz⟩)) (fun q h=>(ic q h.1 h.2).1)
  have linear (i:Fin 4) : fderiv ℝ φ (initialSlice y) (basisVec4 i)=basisVec4 i := by
    change chartJet φ (initialSlice y) i=_
    refine Fin.cases (ic y hy hz).2 (fun a=>?_) i
    rw [WaveEvolution.initial_spatial_jet _ _ ((sφ.contDiffAt (oN.mem_nhds hz)).differentiableAt (by simp)),agree.fderiv_eq,
      ←WaveEvolution.initial_spatial_jet (id:Vec4→Vec4) y differentiableAt_id a]
    simp [chartJet,basisVec4]
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  simp only [map_sum,map_smul,linear,ContinuousLinearMap.id_apply]
  exact (vec4_eq_sum_basisVec4 v).symm

private theorem smoothInverseOn {N:Set Vec4} (oN:IsOpen N) {f:Vec4→Vec4}
    (sf:ContDiffOn ℝ ∞ f N) {a:Vec4} (ha:a∈N) (L:Vec4≃L[ℝ]Vec4)
    (d:HasFDerivAt f (L:Vec4→L[ℝ]Vec4) a) :
    ∃e:OpenPartialHomeomorph Vec4 Vec4,(e:Vec4→Vec4)=f ∧ a∈e.source ∧ e.source⊆N ∧
      ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target := by
  have s:=sf.contDiffAt (oN.mem_nhds ha)
  let e:=s.toOpenPartialHomeomorph f d (by simp)
  have i:fderiv ℝ f a=L:=d.fderiv
  have good : (fderiv ℝ f a).IsInvertible := ⟨L,i.symm⟩
  have ev:∀ᶠ x in 𝓝 a,(fderiv ℝ f x).IsInvertible :=
    (s.fderiv_right (m:=1) (by simp)).continuousAt.tendsto.eventually good.eventually_nhds
  obtain ⟨V,sub,ov,aV⟩:=mem_nhds_iff.mp (inter_mem (oN.mem_nhds ha) ev)
  let E:=e.restrOpen V ov
  have ae:a∈E.source:=⟨s.mem_toOpenPartialHomeomorph_source d (by simp),aV⟩
  have Esub:E.source⊆N:=fun x h=>(sub h.2).1
  have Ereg:ContDiffOn ℝ ∞ (E:Vec4→Vec4) E.source:=sf.mono Esub
  refine ⟨E,rfl,ae,Esub,Ereg,?_⟩
  intro q hq
  have hy:E.symm q∈E.source := E.map_target hq
  have sy:=Ereg.contDiffAt (E.open_source.mem_nhds hy)
  obtain ⟨P,hP⟩:=(sub hy.2).2
  have dy:HasFDerivAt E (P:Vec4→L[ℝ]Vec4) (E.symm q) := by
    rw [hP]; exact (sy.differentiableAt (by simp)).hasFDerivAt
  exact (E.contDiffAt_symm hq dy sy).contDiffWithinAt

/-- Smooth wave coordinates fixing the initial slice to first order. The
coordinates are genuine local diffeomorphisms and solve four metric waves. -/
theorem harmonic_coordinates {h:Sym2Field4} {O:Set Vec4} (o:IsOpen O)
    (sm:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) O) (sy:∀x∈O,(h x).IsSymm)
    (det:∀x∈O,(h x).det≠0) (Ω:Set X) (oΩ:IsOpen Ω) (p:X) (hp:p∈Ω) (hz:initialSlice p∈O)
    (tm:(h (initialSlice p))⁻¹ 0 0<0)
    (sp:∀v:Fin 3→ℝ,v≠0→0<∑i,∑j,(h (initialSlice p))⁻¹ i.succ j.succ*v i*v j) :
    ∃e:OpenPartialHomeomorph Vec4 Vec4,initialSlice p∈e.source ∧ e.source⊆O ∧
      ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target ∧
      (∀x∈e.source,WaveEquation (HarmonicGauge.subsidiaryPrincipal h) (coordSource h) e x) ∧
      ∀y∈Ω,initialSlice y∈e.source→e (initialSlice y)=initialSlice y ∧
        fderiv ℝ (e:Vec4→Vec4) (initialSlice y)=ContinuousLinearMap.id ℝ Vec4 := by
  let W:Set (Vec4×Vec4):={z|z.1∈O}
  have sa:∀a b,ContDiffOn ℝ ∞ (fun z=>HarmonicGauge.subsidiaryPrincipal h z a b) W :=
    (HarmonicGauge.subsidiary_coefficients o sm det).1
  obtain ⟨N,φ,pN,sol,_,_⟩:=WaveEvolution.smooth_quasilinear_wave_local_cauchy
    4 (HarmonicGauge.subsidiaryPrincipal h) (coordSource h) Ω W p initialSlice (fun _=>basisVec4 0)
    oΩ hp (o.preimage continuous_fst) hz WaveEvolution.initialSlice_smooth.contDiffOn contDiffOn_const
    sa (smoothSource o sm det) (fun z h=>(sy z.1 h).inv) tm sp
  have der (y) (hy:y∈Ω) (inN:initialSlice y∈N) :=initial_tangent sol.1 oΩ sol.2.1 sol.2.2.2 hy inN
  have d:HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ Vec4):Vec4→L[ℝ]Vec4) (initialSlice p) := by
    rw [show ((ContinuousLinearEquiv.refl ℝ Vec4):Vec4→L[ℝ]Vec4)=fderiv ℝ φ (initialSlice p) from (der p hp pN).symm]
    exact ((sol.2.1.contDiffAt (sol.1.mem_nhds pN)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e,he,hpE,sub,se,si⟩:=smoothInverseOn sol.1 sol.2.1 pN _ d
  exact ⟨e,hpE,fun z hz=>(sol.2.2.1 z (sub hz)).1,se,si,fun z hz=>by rw [he];exact (sol.2.2.1 z (sub hz)).2,
    fun y hy heN=>by rw [he];exact ⟨(sol.2.2.2 y hy (sub heN)).1,der y hy (sub heN)⟩⟩
end
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

open Finset Matrix
namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
set_option autoImplicit false
local notation "I" => Fin 4
local notation "M" => Matrix I I ℝ

private theorem groups_of_four (f:I→I→I→I→ℝ) :
    (∑a,∑b,∑p,∑q,f a b p q)=∑p,∑q,∑a,∑b,f a b p q := by
  calc
    _ = ∑a,∑p,∑b,∑q,f a b p q := sum_congr rfl fun _ _=>sum_comm
    _ = ∑p,∑a,∑b,∑q,f a b p q := sum_comm
    _ = ∑p,∑a,∑q,∑b,f a b p q := sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_comm
    _ = _ := sum_congr rfl fun _ _=>sum_comm

private theorem contract_transformed (A J T:M) :
    (∑a,∑b,A a b*(∑p,∑q,T p q*J p a*J q b)) = ∑p,∑q,(J*A*J.transpose) p q*T p q := by
  simp_rw [mul_sum]
  rw [groups_of_four]
  refine sum_congr rfl fun p _=>sum_congr rfl fun q _=>?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

/-- In a real smooth coordinate change, harmonicity of the coordinate functions
is exactly vanishing of the contracted Christoffel symbols in the new chart.
This is the finite-frame algebra; the native pullback and wave laws provide
the two displayed identities. -/
theorem harmonic_coordinate_contraction (A J:M) (hj:IsUnit J.det) (C B H:I→I→I→ℝ)
    (transform:∀s a b,C s a b=∑l,J⁻¹ s l*((∑p,∑q,B l p q*J p a*J q b)+H l a b))
    (wave:∀k,(∑a,∑b,A a b*H k a b)=∑s,(∑a,∑b,A a b*C s a b)*J k s) :
    ∀k,(∑p,∑q,(J*A*J.transpose) p q*B k p q)=0 := by
  intro k
  have law(a b:I) : (∑p,∑q,B k p q*J p a*J q b)=(∑s,J k s*C s a b)-H k a b := by
    let v:=fun l=>((∑p,∑q,B l p q*J p a*J q b)+H l a b)
    have one:(fun s=>C s a b)= (J⁻¹).mulVec v :=funext fun s=>transform s a b
    have rr:J.mulVec (fun s=>C s a b)=v :=by rw [one,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hj,Matrix.one_mulVec]
    have rrk:=congrFun rr k
    change (∑s,J k s*C s a b)=(∑p,∑q,B k p q*J p a*J q b)+H k a b at rrk
    linarith
  have commute:(∑a,∑b,A a b*(∑s,J k s*C s a b))=∑s,(∑a,∑b,A a b*C s a b)*J k s := by
    simp_rw [mul_sum,sum_mul]
    calc
      _ = ∑a,∑s,∑b,A a b*(J k s*C s a b) := sum_congr rfl fun _ _=>sum_comm
      _ = ∑s,∑a,∑b,A a b*(J k s*C s a b) := sum_comm
      _ = _ := sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
  rw [←contract_transformed A J (B k)]
  simp_rw [law,mul_sub,sum_sub_distrib]
  rw [commute,wave,sub_self]
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.BlackHoleUniqueness.HarmonicGauge
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem inverse_under_push (J B H:M) (j:IsUnit J.det) (eq:H=J.transpose*B*J) :
    J*H⁻¹*J.transpose=B⁻¹ := by
  have jt:IsUnit J.transpose.det:=by simpa using j
  rw [eq,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  calc
    _=(J*J⁻¹)*B⁻¹*(J.transpose⁻¹*J.transpose) := by simp only [Matrix.mul_assoc]
    _=_ := by rw [Matrix.mul_nonsing_inv _ j,Matrix.nonsing_inv_mul _ jt,Matrix.one_mul,Matrix.mul_one]

private theorem jet_component {Φ:Vec4→Vec4} {x:Vec4} (d:DifferentiableAt ℝ Φ x) (k a:Fin 4) :
    chartJet Φ x a k=jacobianMat4 Φ x k a := by
  let p:Vec4→L[ℝ]ℝ:=EuclideanSpace.proj k
  have e:(fun z=>Φ z k)=p ∘ Φ:=rfl
  change (fderiv ℝ Φ x (basisVec4 a)) k=fderiv ℝ (fun z=>Φ z k) x (basisVec4 a)
  rw [e,fderiv_comp x p.differentiableAt d,p.fderiv]
  rfl

/-- The scalar covariant wave equations defining a coordinate chart imply that
the original upper harmonic gauge vanishes for its transformed metric.
Both the actual finite-frame Christoffel pullback theorem and the native nonlinear
coordinate-wave operator are used; no connection transformation assumption remains. -/
theorem harmonic_gauge_in_wave_coordinates {Φ:Vec4→Vec4} {h B:Sym2Field4} {U V:Set Vec4}
    (oU:IsOpen U) (oV:IsOpen V) (maps:MapsTo Φ U V) (sm:ContDiffOn ℝ ∞ Φ U)
    (breg:∀p q,ContDiffOn ℝ ∞ (fun z=>B z p q) V)
    (bsym:∀z∈V,(B z).IsSymm) (bdet:∀z∈V,(B z).det≠0)
    (pb:∀x∈U,h x=pullbackSym2_4 Φ B x)
    (jd:∀x∈U,(jacobianMat4 Φ x).det≠0)
    (wave:∀x∈U,WaveEquation (subsidiaryPrincipal h) (coordSource h) Φ x) {x:Vec4} (hx:x∈U) :
    ∀k,contractedGamma B (Φ x) k=0 := by
  let J:=jacobianMat4 Φ x
  let A: M := (h x)⁻¹
  let H:=fun k a b=>pderiv4 a (pderiv4 b (fun z=>Φ z k)) x
  have j:IsUnit J.det:=isUnit_iff_ne_zero.2 (jd x hx)
  have d: DifferentiableAt ℝ Φ x := (sm.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp)
  have pull(s a b:Fin 4):christoffel4 h x s a b=
      ∑l,J⁻¹ s l*((∑p,∑q,christoffel4 B (Φ x) l p q*J p a*J q b)+H l a b) :=
    (christoffel4_congr_open oU pb hx s a b).trans (christoffel4_pullback_on oU oV maps
      (sm.of_le (by norm_num)) (fun p q=>(breg p q).of_le (by norm_num)) bsym hx j
      (isUnit_iff_ne_zero.2 (bdet _ (maps hx))) s a b)
  have expanded(k:Fin 4):(∑a,∑b,A a b*H k a b)=∑s,(∑a,∑b,A a b*christoffel4 h x s a b)*J k s := by
    calc
      _ = coordSource h (x,Φ x,chartJet Φ x) k := wave x hx k
      _ = ∑s,contractedGamma h x s*(chartJet Φ x s) k := by
        change (EuclideanSpace.proj k:Vec4→L[ℝ]ℝ) (∑s:Fin 4,contractedGamma h x s • chartJet Φ x s)=_
        simp [map_sum,map_smul,smul_eq_mul]
      _ = _ := sum_congr rfl fun s _=>congrArg (fun t:ℝ=>contractedGamma h x s*t) (jet_component d k s)
  have inv := inverse_under_push J (B (Φ x)) (h x) j (pb x hx)
  have z:=harmonic_coordinate_contraction A J j (christoffel4 h x) (christoffel4 B (Φ x)) H pull expanded
  intro k
  unfold contractedGamma
  rw [←inv]
  exact z k
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open Filter
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem jacobian_action {Φ:Vec4→Vec4} {x:Vec4} (d:DifferentiableAt ℝ Φ x) (v:Vec4) :
    (fderiv ℝ Φ x v).ofLp=(jacobianMat4 Φ x).mulVec v.ofLp := by
  funext k
  let p:Vec4→L[ℝ]ℝ:=EuclideanSpace.proj k
  calc
    _ = p ((fderiv ℝ Φ x) (∑i:Fin 4,v i • basisVec4 i)) :=
      congrArg (fun z:Vec4=>p ((fderiv ℝ Φ x) z)) (vec4_eq_sum_basisVec4 v)
    _ = ∑i:Fin 4,v i*(chartJet Φ x i) k := by simp only [map_sum,map_smul,smul_eq_mul];rfl
    _ = ∑i:Fin 4,jacobianMat4 Φ x k i*v i :=sum_congr rfl fun a _=>by rw [jet_component d k a,mul_comm]
    _ = _ := rfl

private theorem jacobian_chain {Φ Ψ:Vec4→Vec4} {x:Vec4}
    (d:DifferentiableAt ℝ Φ x) (e:DifferentiableAt ℝ Ψ (Φ x)) :
    jacobianMat4 (Ψ ∘ Φ) x=(jacobianMat4 Ψ (Φ x))*(jacobianMat4 Φ x) := by
  ext i j
  rw [←jet_component (e.comp x d)]
  have act:=congrFun (jacobian_action e (chartJet Φ x j)) i
  change (fderiv ℝ (Ψ∘Φ) x (basisVec4 j)) i=_
  rw [fderiv_comp x e d]
  apply act.trans
  simp only [Matrix.mulVec,Matrix.mul_apply,dotProduct]
  exact sum_congr rfl fun k _=>congrArg (fun t:ℝ=>jacobianMat4 Ψ (Φ x) i k*t) (jet_component d k j)

private theorem jacobian_ident (x:Vec4) : jacobianMat4 id x=1 := by
  ext i j
  rw [←jet_component differentiableAt_id]
  change (fderiv ℝ id x (basisVec4 j)) i=(1:M) i j
  simp [basisVec4_apply,Matrix.one_apply]

private theorem jacobian_agree {Φ Ψ:Vec4→Vec4} {x:Vec4} (h:Φ=ᶠ[𝓝 x] Ψ) :
    jacobianMat4 Φ x=jacobianMat4 Ψ x :=by
  ext i j
  exact pderiv4_eq_of_eventuallyEq (h.mono fun y e=>congrArg (fun v:Vec4=>v i) e) j

/-- Jacobians of a genuine smooth chart and its inverse are two-sided inverses
at each point, without a separate determinant assumption. -/
theorem jacobian_inverse (e:OpenPartialHomeomorph Vec4 Vec4)
    (se:ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source)
    (si:ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target) {x:Vec4} (hx:x∈e.source) :
    let J:=jacobianMat4 e x
    let K:=jacobianMat4 e.symm (e x)
    K*J=1 ∧ J*K=1 ∧ J.det≠0 ∧ K.det≠0 := by
  let J:=jacobianMat4 e x
  let K:=jacobianMat4 e.symm (e x)
  have hy:=e.map_source hx
  have d: DifferentiableAt ℝ (e:Vec4→Vec4) x := (se.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have s: DifferentiableAt ℝ (e.symm:Vec4→Vec4) (e x) := (si.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hw:(e.symm:Vec4→Vec4)∘e=ᶠ[𝓝 x] id:=Filter.mem_of_superset (e.open_source.mem_nhds hx) (fun y hy=>e.left_inv hy)
  have hv:(e:Vec4→Vec4)∘e.symm=ᶠ[𝓝 (e x)] id:=Filter.mem_of_superset (e.open_target.mem_nhds hy) (fun z hz=>e.right_inv hz)
  have left:K*J=1:=(jacobian_chain d s).symm.trans ((jacobian_agree hw).trans (jacobian_ident x))
  have ex:=e.left_inv hx
  have d':DifferentiableAt ℝ (e:Vec4→Vec4) (e.symm (e x)):=by rw [ex];exact d
  have right:= (jacobian_chain s d').symm.trans ((jacobian_agree hv).trans (jacobian_ident (e x)))
  rw [ex] at right
  have det:=congrArg Matrix.det left
  rw [Matrix.det_mul,Matrix.det_one] at det
  have nz:K.det*J.det≠0:=by rw [det];exact one_ne_zero
  exact ⟨left,right,(mul_ne_zero_iff.1 nz).2,(mul_ne_zero_iff.1 nz).1⟩

/-- Pushing a metric forward using the inverse chart and pulling it back returns
the original metric on the actual open source. -/
theorem pullback_inverse_chart (h:Sym2Field4) (e:OpenPartialHomeomorph Vec4 Vec4)
    (se:ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source)
    (si:ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target) {x:Vec4} (hx:x∈e.source) :
    pullbackSym2_4 e (pullbackSym2_4 e.symm h) x=h x := by
  let J:=jacobianMat4 e x
  let K:=jacobianMat4 e.symm (e x)
  have lk:K*J=1:=(jacobian_inverse e se si hx).1
  have tr:J.transpose*K.transpose=1:=by rw [←Matrix.transpose_mul,lk,Matrix.transpose_one]
  change J.transpose*(K.transpose*h (e.symm (e x))*K)*J=h x
  rw [e.left_inv hx]
  calc
    _=(J.transpose*K.transpose)*h x*(K*J) := by simp only [Matrix.mul_assoc]
    _=_ :=by rw [tr,lk,Matrix.one_mul,Matrix.mul_one]

end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem quad_as_dot (A:M) (v:Vec4) :
    quadForm4 A v=dotProduct v.ofLp (A.mulVec v.ofLp) := by
  unfold quadForm4 bilinForm4 dotProduct Matrix.mulVec
  refine sum_congr rfl fun i _=>?_
  change (∑j,A i j*v i*v j)=v i*(∑j,A i j*v j)
  rw [Finset.mul_sum];exact sum_congr rfl fun j _=>by ring

private theorem quad_congruence (A J:M) (v:Vec4) :
    quadForm4 (J.transpose*A*J) v=quadForm4 A (J.toEuclideanLin v) := by
  rw [quad_as_dot,quad_as_dot]
  change dotProduct v.ofLp ((J.transpose*A*J).mulVec v.ofLp)=dotProduct (J.mulVec v.ofLp) (A.mulVec (J.mulVec v.ofLp))
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

/-- Lorentzian signature in the repository's exact (1,3) convention is
invariant under any nonsingular change of real tangent basis. -/
theorem lorentzian_congruence (A J:M) (L:IsLorentzianMatrix4 A) (j:IsUnit J.det) :
    IsLorentzianMatrix4 (J.transpose*A*J) := by
  have right(v:Vec4):J.toEuclideanLin (J⁻¹.toEuclideanLin v)=v:=by
    apply WithLp.ofLp_injective
    change J.mulVec (J⁻¹.mulVec v.ofLp)=v.ofLp
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ j,Matrix.one_mulVec]
  refine ⟨?_,?_,?_,?_⟩
  · change (J.transpose*A*J).transpose=J.transpose*A*J
    simp [Matrix.transpose_mul,L.isSymm.eq,Matrix.mul_assoc]
  · rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    calc
      J.det*A.det*J.det = A.det*J.det^2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos L.det_neg (sq_pos_of_ne_zero (isUnit_iff_ne_zero.1 j))
  · obtain ⟨t,ht⟩:=L.timelike_exists
    exact ⟨J⁻¹.toEuclideanLin t,by rw [quad_congruence,right];exact ht⟩
  · obtain ⟨t,u,v,h⟩:=L.spacelike3_exists
    refine ⟨J⁻¹.toEuclideanLin t,J⁻¹.toEuclideanLin u,J⁻¹.toEuclideanLin v,?_⟩
    intro a b c ne
    rw [quad_congruence];simpa only [map_add,map_smul,right] using h a b c ne

/-- The standard smooth vacuum Einstein predicate on a chart, not just an
algebraic scalar model, is preserved under smooth local coordinate changes. -/
theorem vacuum_pullback {h:Sym2Field4} {Φ:Vec4→Vec4} {U V:Set Vec4}
    (vac:SatisfiesEinsteinVacuum4 h V) (oU:IsOpen U) (maps:MapsTo Φ U V)
    (sm:ContDiffOn ℝ ∞ Φ U) (jd:∀x∈U,(jacobianMat4 Φ x).det≠0) :
    SatisfiesEinsteinVacuum4 (pullbackSym2_4 Φ h) U := by
  have J(i j:Fin 4):ContDiffOn ℝ ∞ (fun x=>jacobianMat4 Φ x i j) U:=by
    have component:ContDiffOn ℝ ∞ (fun x=>Φ x i) U:=(EuclideanSpace.proj i:Vec4→L[ℝ]ℝ).contDiff.comp_contDiffOn sm
    have reg:ContDiffOn ℝ ∞ (fderiv ℝ (fun x=>Φ x i)) U:=fun x hx=>
      ((component.contDiffAt (oU.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
    exact reg.clm_apply contDiffOn_const
  have H i j:ContDiffOn ℝ ∞ (fun x=>h (Φ x) i j) U:=(vac.smooth i j).comp sm maps
  refine ⟨oU,?_,fun x hx=>lorentzian_congruence _ _ (vac.lorentzian _ (maps hx)) (isUnit_iff_ne_zero.2 (jd x hx)),?_⟩
  · intro i j
    simp only [pullbackSym2_4,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _=>(ContDiffOn.sum fun l _=>(J l i).mul (H l k)).mul (J k j)
  · intro x hx i j
    rw [ricci4_pullback_on oU vac.isOpen_domain maps (sm.of_le (by norm_num)) (fun a b=>(vac.smooth a b).of_le (by norm_num))
      (fun y hy=>(vac.lorentzian y hy).isSymm) hx (isUnit_iff_ne_zero.2 (jd x hx))
      (isUnit_iff_ne_zero.2 (ne_of_lt (vac.lorentzian _ (maps hx)).det_neg))]
    simp [vac.ricci_zero _ (maps hx)]

end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- Fixing the embedded initial surface, even without fixing the normal, kills
the two-horizontal Hessian of the transition map. This is precisely the
extra term in the genuine connection transformation law. -/
theorem slice_tangential_hessian {Φ:Vec4→Vec4} {U:Set Vec4} {Ω:Set Vec3}
    (oU:IsOpen U) (oΩ:IsOpen Ω) (sm:ContDiffOn ℝ ∞ Φ U)
    (fix:∀y∈Ω,initialSlice y∈U→Φ (initialSlice y)=initialSlice y)
    {y:Vec3} (hy:y∈Ω) (zy:initialSlice y∈U) (k:Fin 4) (a b:Fin 3) :
    pderiv4 a.succ (pderiv4 b.succ (fun z=>Φ z k)) (initialSlice y)=0 := by
  let D:=Ω∩initialSlice ⁻¹' U
  have oD:IsOpen D:=oΩ.inter (oU.preimage WaveEvolution.initialSlice_smooth.continuous)
  have horiz(x:Vec3)(hx:x∈D):jacobianMat4 Φ (initialSlice x) k b.succ=(1:M) k b.succ := by
    have agree:Φ∘initialSlice=ᶠ[𝓝 x](id:Vec4→Vec4)∘initialSlice:=
      Filter.mem_of_superset (oD.mem_nhds hx) (fun z hz=>fix z hz.1 hz.2)
    have d := (sm.contDiffAt (oU.mem_nhds hx.2)).differentiableAt (by simp)
    have h:chartJet Φ (initialSlice x) b.succ=chartJet (id:Vec4→Vec4) (initialSlice x) b.succ := by
      rw [WaveEvolution.initial_spatial_jet _ _ d,agree.fderiv_eq,
        ←WaveEvolution.initial_spatial_jet (id:Vec4→Vec4) x differentiableAt_id b]
    rw [←jet_component d,←jacobian_ident (initialSlice x),←jet_component differentiableAt_id,h]
  have agree:((pderiv4 b.succ (fun z=>Φ z k))∘ initialSlice)=ᶠ[𝓝 y](fun _=> (1:M) k b.succ):=
    Filter.mem_of_superset (oD.mem_nhds ⟨hy,zy⟩) (fun x hx=>horiz x hx)
  have c:ContDiffAt ℝ ∞ (fun z=>Φ z k) (initialSlice y) :=
    (EuclideanSpace.proj k:Vec4→L[ℝ]ℝ).contDiff.contDiffAt.comp _ (sm.contDiffAt (oU.mem_nhds zy))
  have reg:ContDiffAt ℝ 1 (pderiv4 b.succ (fun z=>Φ z k)) (initialSlice y) :=
    (c.fderiv_right (by simp)).clm_apply contDiffAt_const
  rw [tangential_trace (reg.differentiableAt one_ne_zero) agree a]
  simp [pderiv3]

/-- A coordinate change fixing the initial surface and its first derivative
preserves its actual covariant and extrinsic forms. No time velocity is assumed. -/
theorem slice_forms_under_identity {Φ:Vec4→Vec4} {h:Sym2Field4} {U V:Set Vec4} {Ω:Set Vec3}
    (oU:IsOpen U) (oV:IsOpen V) (oΩ:IsOpen Ω) (maps:MapsTo Φ U V) (sm:ContDiffOn ℝ ∞ Φ U)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) V) (sy:∀z∈V,(h z).IsSymm) (dt:∀z∈V,(h z).det≠0)
    (fix:∀y∈Ω,initialSlice y∈U→Φ (initialSlice y)=initialSlice y)
    {y:Vec3} (hy:y∈Ω) (zy:initialSlice y∈U) (J:jacobianMat4 Φ (initialSlice y)=1) :
    pullbackSym2_4 Φ h (initialSlice y)=h (initialSlice y) ∧
    ∀ i j:Fin 3,christoffel4 (pullbackSym2_4 Φ h) (initialSlice y) 0 i.succ j.succ=christoffel4 h (initialSlice y) 0 i.succ j.succ := by
  have f:=fix y hy zy
  refine ⟨by simp [pullbackSym2_4,J,f],?_⟩
  intro i j
  have jd:IsUnit (jacobianMat4 Φ (initialSlice y)).det:=by rw [J,Matrix.det_one];exact isUnit_one
  rw [christoffel4_pullback_on oU oV maps (sm.of_le (by norm_num)) (fun a b=>(hs a b).of_le (by norm_num)) sy zy jd
    (isUnit_iff_ne_zero.2 (dt _ (maps zy)))]
  simp [J,f,slice_tangential_hessian oU oΩ sm fix hy zy,Matrix.one_apply]
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem jac_of_identity_deriv {f:Vec4→Vec4} {x:Vec4} (d:DifferentiableAt ℝ f x)
    (h:fderiv ℝ f x=ContinuousLinearMap.id ℝ Vec4) : jacobianMat4 f x=1 := by
  ext i j
  rw [←jet_component d]
  change (fderiv ℝ f x (basisVec4 j)) i=(1:M) i j
  simp [h,basisVec4_apply,Matrix.one_apply]

/-- An arbitrary smooth vacuum metric whose *initial surface only* is in
unit-lapse zero-shift coordinates admits actual harmonic coordinates preserving
both fundamental forms and the marked normal. No preexisting harmonic chart,
coordinate wave solution or vanishing harmonic gauge is assumed. -/
theorem normalized_vacuum_has_harmonic_chart {h:Sym2Field4} {O:Set Vec4}
    (vac:SatisfiesEinsteinVacuum4 h O) {Ω:Set Vec3} (oΩ:IsOpen Ω) {p:Vec3} (hp:p∈Ω)
    (g k:Sym2Field3) (pos:∀y∈Ω,(g y).PosDef) (zp:initialSlice p∈O)
    (ini:∀y∈Ω,initialSlice y∈O→h (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h (initialSlice y) 0 i.succ j.succ=k y i j) :
    ∃e:OpenPartialHomeomorph Vec4 Vec4,initialSlice p∈e.source ∧ e.source⊆O ∧
      ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target ∧
      (∀y∈Ω,initialSlice y∈e.source→e (initialSlice y)=initialSlice y ∧ jacobianMat4 e (initialSlice y)=1) ∧
      let B:=pullbackSym2_4 e.symm h
      let V:=e.source∩e.target
      initialSlice p∈V ∧ SatisfiesEinsteinVacuum4 B V ∧ (∀z∈V,∀s,contractedGamma B z s=0) ∧
      ∀y∈Ω,initialSlice y∈V→B (initialSlice y)=border (-1) 0 (g y) ∧
        ∀i j:Fin 3,-christoffel4 B (initialSlice y) 0 i.succ j.succ=k y i j := by
  have val:=(ini p hp zp).1
  have tm:(h (initialSlice p))⁻¹ 0 0<0:=by rw [val,gaussian_inverse (pos p hp),border_00];norm_num
  have sp(v:Fin 3→ℝ)(hv:v≠0):0<∑i,∑j,(h (initialSlice p))⁻¹ i.succ j.succ*v i*v j:=by
    rw [val];exact gaussian_spatial_positive (pos p hp) hv
  obtain ⟨e,pS,sub,se,si,wave,fix⟩:=harmonic_coordinates vac.isOpen_domain vac.smooth
    (fun z hz=>(vac.lorentzian z hz).isSymm) (fun z hz=>ne_of_lt (vac.lorentzian z hz).det_neg) Ω oΩ p hp zp tm sp
  let B:=pullbackSym2_4 e.symm h
  let V:=e.source∩e.target
  have oV:IsOpen V:=e.open_source.inter e.open_target
  have jd(x)(hx:x∈e.source): (jacobianMat4 e x).det≠0:=(jacobian_inverse e se si hx).2.2.1
  have jd'(x)(hx:x∈e.target): (jacobianMat4 e.symm x).det≠0:=(jacobian_inverse e.symm si se hx).2.2.1
  have jfix(y)(hy:y∈Ω)(zy:initialSlice y∈e.source):jacobianMat4 e (initialSlice y)=1:=
    jac_of_identity_deriv ((se.contDiffAt (e.open_source.mem_nhds zy)).differentiableAt (by simp)) (fix y hy zy).2
  have back:MapsTo e.symm e.target O:=fun z hz=>sub (e.map_target hz)
  have real:SatisfiesEinsteinVacuum4 B e.target:=vacuum_pullback vac e.open_target back si jd'
  have bV:Set.MapsTo e.symm V O:=fun _ h=>back h.2
  have Vt:V⊆e.target:=fun _ h=>h.2
  have bfix(y)(hy:y∈Ω)(zy:initialSlice y∈V):e.symm (initialSlice y)=initialSlice y:=by
    have left:=e.left_inv zy.1
    rw [(fix y hy zy.1).1] at left
    exact left
  have bJ(y)(hy:y∈Ω)(zy:initialSlice y∈V):jacobianMat4 e.symm (initialSlice y)=1:=by
    have I:jacobianMat4 e.symm (e (initialSlice y))*jacobianMat4 e (initialSlice y)=1:=(jacobian_inverse e se si zy.1).1
    rw [(fix y hy zy.1).1,jfix y hy zy.1,Matrix.mul_one] at I
    exact I
  have pT:=e.map_source pS
  rw [(fix p hp pS).1] at pT
  refine ⟨e,pS,sub,se,si,fun y hy z=>⟨(fix y hy z).1,jfix y hy z⟩,⟨pS,pT⟩,
    ⟨oV,fun i j=>(real.smooth i j).mono Vt,fun z hz=>real.lorentzian z hz.2,fun z hz=>real.ricci_zero z hz.2⟩,?_,?_⟩
  · intro z hz
    have g:=harmonic_gauge_in_wave_coordinates e.open_source e.open_target (fun x hx=>e.map_source hx) se real.smooth
      (fun x hx=>(real.lorentzian x hx).isSymm) (fun x hx=>ne_of_lt (real.lorentzian x hx).det_neg)
      (fun x hx=>(pullback_inverse_chart h e se si hx).symm) jd wave (e.map_target hz.2)
    rw [e.right_inv hz.2] at g
    exact g
  · intro y hy zy
    have f:=slice_forms_under_identity oV vac.isOpen_domain oΩ bV (si.mono Vt) vac.smooth
      (fun x hx=>(vac.lorentzian x hx).isSymm) (fun x hx=>ne_of_lt (vac.lorentzian x hx).det_neg) bfix hy zy (bJ y hy zy)
    have input:=ini y hy (sub zy.1)
    exact ⟨f.1.trans input.1,fun i j=>(congrArg Neg.neg (f.2 i j)).trans (input.2 i j)⟩
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

open Finset Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.BlackHoleUniqueness TruthMines.BlackHoleUniqueness.HarmonicReduced
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.GaussianData
set_option autoImplicit false
/-- Geometric initial forms together with harmonic coordinates fix all ten normal
velocities. This is the reverse direction needed for geometric uniqueness. -/
private theorem gauge_fixes_velocity {h:Sym2Field4} {g k:Sym2Field3} {x:Vec3}
    (pos:(g x).PosDef) (value:h (initialSlice x)=border (-1) 0 (g x))
    (sy:∀ᶠ y in 𝓝 (initialSlice x),(h y).IsSymm)
    (space:∀(a:Fin 3)(i j:Fin 4),DG h (initialSlice x) a.succ i j=
      border 0 0 (fun i j=>pderiv3 a (fun y=>g y i j) x) i j)
    (second:∀i j:Fin 3,-christoffel4 h (initialSlice x) 0 i.succ j.succ=k x i j)
    (gauge:∀i,HarmonicReduced.gauge h i (initialSlice x)=0) :
    ∀i j:Fin 4,DG h (initialSlice x) 0 i j=velocityMatrix g k x i j := by
  let z:=initialSlice x
  have st(i j:Fin 3):DG h z 0 i.succ j.succ= -2*k x i j := by
    have H:=second i j
    change -((1/2:ℝ)*∑d,(h (initialSlice x))⁻¹ 0 d*
      (DG h (initialSlice x) i.succ j.succ d+DG h (initialSlice x) j.succ i.succ d-DG h (initialSlice x) d i.succ j.succ))=k x i j at H
    rw [value,gaussian_inverse pos] at H
    simp only [split_time,border_00,border_0s,Pi.zero_apply,space,zero_mul,sum_const_zero,add_zero] at H
    change -(1/2 * (-1*(0+0-DG h (initialSlice x) 0 i.succ j.succ)))=k x i j at H
    dsimp only [z];linarith
  have tr:(∑a,∑b,(g x)⁻¹ a b*(0-(1/2:ℝ)*(-2*k x a b)))=covTrace3 g k x := by
    unfold covTrace3
    exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
  have time:DG h z 0 0 0=2*covTrace3 g k x := by
    have G:=gauge 0
    unfold HarmonicReduced.gauge at G
    rw [value,gaussian_inverse pos] at G
    simp only [split_time,gaugeNum,space,border_00,border_s0,border_0s,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,zero_add] at G
    change DG h (initialSlice x) 0 0 0=_
    simp only [z] at st
    simp_rw [st] at G
    change -1*(DG h (initialSlice x) 0 0 0-(1/2:ℝ)*DG h (initialSlice x) 0 0 0) + (∑a:Fin 3,∑b:Fin 3,(g x)⁻¹ a b*(0-(1/2:ℝ)*(-2*k x a b)))=0 at G
    rw [tr] at G
    linarith
  have mix(j:Fin 3): DG h z 0 j.succ 0=shiftRate g x j := by
    have G:=gauge j.succ
    unfold HarmonicReduced.gauge at G
    rw [value,gaussian_inverse pos] at G
    simp only [split_time,gaugeNum,space,border_00,border_s0,border_0s,border_ss,Pi.zero_apply,zero_mul,
      sum_const_zero,add_zero,zero_add] at G
    change -1*(DG h (initialSlice x) 0 j.succ 0-(1/2:ℝ)*0)+shiftRate g x j=0 at G
    dsimp only [z];linarith
  have covsym(i j:Fin 4): DG h z 0 i j=DG h z 0 j i :=
    pderiv4_eq_of_eventuallyEq (sy.mono fun _ hy=>hy.apply j i) 0
  intro i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · exact time
  · exact (covsym 0 b.succ).trans (mix b)
  · exact mix a
  · exact st a b

/-- A vacuum metric in actual harmonic coordinates with a normalized marked
initial surface yields the ten-component Cauchy solution. The initial velocities
are recovered solely from the two initial geometric forms. -/
theorem normalized_harmonic_metric_is_solution (h:Sym2Field4) (Ω:Set Vec3) (oΩ:IsOpen Ω)
    (O:Set Vec4) (vac:SatisfiesEinsteinVacuum4 h O) (g k:Sym2Field3)
    (harm:∀z∈O,∀s,contractedGamma h z s=0)
    (pos:∀y∈Ω,(g y).PosDef)
    (ini:∀y∈Ω,initialSlice y∈O→h (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h (initialSlice y) 0 i.succ j.succ=k y i j) :
    IsSolution reducedPrincipal reducedSource Ω metricDomain
      (fun y=>pack (border (-1) 0 (g y))) (fun y=>pack (velocityMatrix g k y)) O (fun z=>pack (h z)) := by
  let u:=fun z=>pack (h z)
  let H:=fun z=>metricMatrix (u z)
  have op:=vac.isOpen_domain
  have rep(z)(hz:z∈O):H z=h z:=matrix_pack (vac.lorentzian z hz).isSymm
  have reg:ContDiffOn ℝ ∞ u O := by
    apply contDiffOn_piLp' 2
    intro c
    obtain ⟨i,j,rfl⟩:=metricSlot_surjective c
    exact (vac.smooth i j).congr fun z hz=>congrArg (fun M:Mat4=>M i j) (rep z hz)
  have dom(z)(hz:z∈O):(z,u z)∈metricDomain := by
    change (H z).det≠0
    rw [rep z hz];exact ne_of_lt (vac.lorentzian z hz).det_neg
  have cg(z)(hz:z∈O)(s):contractedGamma H z s=0 := by
    calc
      _ = contractedGamma h z s := by
        unfold contractedGamma
        rw [rep z hz]
        exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>congrArg _ (christoffel4_congr_open op rep hz s a b)
      _ = _ := harm z hz s
  refine ⟨op,reg,fun z hz=>⟨dom z hz,(vacuum_iff_ten_wave u op (reg.of_le (by norm_num)) dom cg hz).1
    (fun i j=>(ricci4_congr_open op rep hz i j).trans (vac.ricci_zero z hz i j))⟩,?_⟩
  intro y hy yo
  obtain ⟨val,sec⟩:=ini y hy yo
  refine ⟨congrArg pack val,?_⟩
  have openD:IsOpen (Ω∩initialSlice ⁻¹' O):=oΩ.inter (op.preimage WaveEvolution.initialSlice_smooth.continuous)
  have ev:∀ᶠ y' in 𝓝 y,h (initialSlice y')=border (-1) 0 (g y') :=
    Filter.mem_of_superset (openD.mem_nhds ⟨hy,yo⟩) (fun x hx=>(ini x hx.1 hx.2).1)
  have sy:∀ᶠ z in 𝓝 (initialSlice y),(h z).IsSymm :=
    Filter.mem_of_superset (op.mem_nhds yo) (fun z hz=>(vac.lorentzian z hz).isSymm)
  have v:=gauge_fixes_velocity (pos y hy) val sy
    (gaussian_spatial_jet (fun i j=>((vac.smooth i j).contDiffAt (op.mem_nhds yo)).differentiableAt (by simp)) ev)
    sec ((contractedGamma_zero_iff h _ sy (isUnit_iff_ne_zero.2 (ne_of_lt (vac.lorentzian _ yo).det_neg))).1 (harm _ yo))
  have du: DifferentiableAt ℝ u (initialSlice y) := (reg.contDiffAt (op.mem_nhds yo)).differentiableAt (by simp)
  have jet:metricMatrix (chartJet u (initialSlice y) 0)=velocityMatrix g k y := by
    ext i j
    have der:DG H (initialSlice y) 0 i j=DG h (initialSlice y) 0 i j :=
      pderiv4_eq_of_eventuallyEq (Filter.mem_of_superset (op.mem_nhds yo)
        (fun z hz=>congrArg (fun M:Mat4=>M i j) (rep z hz))) 0
    exact (congrArg (fun t:OneJet=>t 0 i j) (metricMatrix_chartJet du)).symm.trans (der.trans (v i j))
  have recover (v:MetricValues):pack (metricMatrix v)=v:=by
    apply metricStateEquiv.injective;apply Subtype.ext;exact matrix_pack (metricMatrix_symmetric v)
  exact (recover _).symm.trans (congrArg pack jet)


/-- Two smooth vacuum metrics in genuinely normalized *harmonic* charts with the
same induced metric and second fundamental form agree near the marked point.
No equality of arbitrary coordinate time derivatives is assumed. -/
theorem normalized_harmonic_germ_unique {Ω:Set Vec3} (oΩ:IsOpen Ω) {p:Vec3} (hp:p∈Ω)
    (g k:Sym2Field3) (pos:∀y∈Ω,(g y).PosDef)
    {O₁ O₂:Set Vec4} (h₁ h₂:Sym2Field4)
    (vac₁:SatisfiesEinsteinVacuum4 h₁ O₁) (vac₂:SatisfiesEinsteinVacuum4 h₂ O₂)
    (p₁:initialSlice p∈O₁) (p₂:initialSlice p∈O₂)
    (harm₁:∀z∈O₁,∀s,contractedGamma h₁ z s=0)
    (harm₂:∀z∈O₂,∀s,contractedGamma h₂ z s=0)
    (ini₁:∀y∈Ω,initialSlice y∈O₁→h₁ (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h₁ (initialSlice y) 0 i.succ j.succ=k y i j)
    (ini₂:∀y∈Ω,initialSlice y∈O₂→h₂ (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h₂ (initialSlice y) 0 i.succ j.succ=k y i j) :
    ∃W:Set Vec4,IsOpen W ∧ initialSlice p∈W ∧ W⊆O₁∩O₂ ∧ EqOn h₁ h₂ W := by
  let u:=fun z=>pack (h₁ z)
  let v:=fun z=>pack (h₂ z)
  let b₀:=fun y=>pack (border (-1) 0 (g y))
  let b₁:=fun y=>pack (velocityMatrix g k y)
  let D:=Ω∩initialSlice ⁻¹' (O₁∩O₂)
  have oD:IsOpen D:=oΩ.inter ((vac₁.isOpen_domain.inter vac₂.isOpen_domain).preimage WaveEvolution.initialSlice_smooth.continuous)
  have pD:p∈D:=⟨hp,p₁,p₂⟩
  have su:IsSolution reducedPrincipal reducedSource Ω metricDomain b₀ b₁ O₁ u:=
    normalized_harmonic_metric_is_solution h₁ Ω oΩ O₁ vac₁ g k harm₁ pos ini₁
  have sv:IsSolution reducedPrincipal reducedSource Ω metricDomain b₀ b₁ O₂ v:=
    normalized_harmonic_metric_is_solution h₂ Ω oΩ O₂ vac₂ g k harm₂ pos ini₂
  have incl:MapsTo initialSlice D O₁:=fun _ h=>h.2.1
  have grad:ContDiffOn ℝ ∞ (fderiv ℝ u) O₁:=fun z hz=>
    ((su.2.1.contDiffAt (su.1.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  have jet:ContDiffOn ℝ ∞ (fun z=>chartJet u z 0) O₁:=grad.clm_apply contDiffOn_const
  have r₀:ContDiffOn ℝ ∞ b₀ D:=
    (su.2.1.comp WaveEvolution.initialSlice_smooth.contDiffOn incl).congr
      (fun y hy=>(su.2.2.2 y hy.1 hy.2.1).1.symm)
  have r₁:ContDiffOn ℝ ∞ b₁ D:=
    (jet.comp WaveEvolution.initialSlice_smooth.contDiffOn incl).congr
      (fun y hy=>(su.2.2.2 y hy.1 hy.2.1).2.symm)
  have reg:(initialSlice p,b₀ p)∈metricDomain:=by rw [←(su.2.2.2 p hp p₁).1];exact (su.2.2.1 _ p₁).1
  have eq:metricMatrix (b₀ p)=border (-1) 0 (g p):=
    matrix_pack (border_symmetric _ _ (pos p hp).isHermitian.isSymm)
  have tm:reducedPrincipal (initialSlice p,b₀ p) 0 0<0:=by
    change (metricMatrix (b₀ p))⁻¹ 0 0<0
    rw [eq,gaussian_inverse (pos p hp),border_00];norm_num
  have sp (a:Fin 3→ℝ)(ha:a≠0):0<∑i,∑j,reducedPrincipal (initialSlice p,b₀ p) i.succ j.succ*a i*a j:=by
    change 0<∑i:Fin 3,∑j:Fin 3,(metricMatrix (b₀ p))⁻¹ i.succ j.succ*a i*a j
    rw [eq];exact gaussian_spatial_positive (pos p hp) ha
  obtain ⟨N,w,_,_,_,unique,_⟩:=reducedVacuumCauchy D p b₀ b₁ oD pD reg r₀ r₁ tm sp
  obtain ⟨U,oU,zU,S,eU⟩:=unique O₁ u p₁ ⟨su.1,su.2.1,su.2.2.1,fun y hy=>su.2.2.2 y hy.1⟩
  obtain ⟨V,oV,zV,T,eV⟩:=unique O₂ v p₂ ⟨sv.1,sv.2.1,sv.2.2.1,fun y hy=>sv.2.2.2 y hy.1⟩
  refine ⟨U∩V,oU.inter oV,⟨zU,zV⟩,fun z hz=>⟨(S hz.1).2,(T hz.2).2⟩,?_⟩
  intro z hz
  exact (matrix_pack (vac₁.lorentzian z (S hz.1).2).isSymm).symm.trans
    ((congrArg metricMatrix ((eU hz.1).symm.trans (eV hz.2))).trans (matrix_pack (vac₂.lorentzian z (T hz.2).2).isSymm))

end TruthMines.VacuumTrappedSurfaces.GaussianData

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- Marked geometric germ uniqueness for smooth vacuum developments in arbitrary
spacetime gauges whose original time vector is the unit normal *on the initial
surface only*. The two charts need not be harmonic or Gaussian off the surface. -/
theorem slice_normalized_geometric_uniqueness {Ω:Set Vec3} (oΩ:IsOpen Ω) {p:Vec3} (hp:p∈Ω)
    (g k:Sym2Field3) (pos:∀y∈Ω,(g y).PosDef)
    {O₁ O₂:Set Vec4} (h₁ h₂:Sym2Field4)
    (vac₁:SatisfiesEinsteinVacuum4 h₁ O₁) (vac₂:SatisfiesEinsteinVacuum4 h₂ O₂)
    (p₁:initialSlice p∈O₁) (p₂:initialSlice p∈O₂)
    (ini₁:∀y∈Ω,initialSlice y∈O₁→h₁ (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h₁ (initialSlice y) 0 i.succ j.succ=k y i j)
    (ini₂:∀y∈Ω,initialSlice y∈O₂→h₂ (initialSlice y)=border (-1) 0 (g y) ∧
      ∀i j:Fin 3,-christoffel4 h₂ (initialSlice y) 0 i.succ j.succ=k y i j) :
    ∃F:OpenPartialHomeomorph Vec4 Vec4,initialSlice p∈F.source ∧ F.source⊆O₁ ∧ F.target⊆O₂ ∧
      IsLocalIsometry4 ⊤ h₁ h₂ F.source F.target F ∧ ContDiffOn ℝ ∞ (F.symm:Vec4→Vec4) F.target ∧
      ∀y∈Ω,initialSlice y∈F.source→F (initialSlice y)=initialSlice y ∧ jacobianMat4 F (initialSlice y)=1 := by
  obtain ⟨a,pA,sA,sa,ra,fixA,ap,V₁,H₁,i₁⟩:=normalized_vacuum_has_harmonic_chart vac₁ oΩ hp g k pos p₁ ini₁
  obtain ⟨b,pB,sB,sb,rb,fixB,bp,V₂,H₂,i₂⟩:=normalized_vacuum_has_harmonic_chart vac₂ oΩ hp g k pos p₂ ini₂
  let A:=pullbackSym2_4 a.symm h₁
  let B:=pullbackSym2_4 b.symm h₂
  obtain ⟨W,oW,zW,inc,eq⟩:=normalized_harmonic_germ_unique oΩ hp g k pos A B V₁ V₂ ap bp H₁ H₂ i₁ i₂
  let F:=a.trans (b.symm.restrOpen W oW)
  have src(x)(hx:x∈F.source):x∈a.source ∧ a x∈b.target ∧ a x∈W:=hx
  have tgt(x)(hx:x∈F.target):x∈b.source ∧ b x∈a.target:=⟨hx.1.1,hx.2⟩
  have cs:ContDiffOn ℝ ∞ (F:Vec4→Vec4) F.source:=rb.comp (sa.mono (fun x hx=>(src x hx).1)) (fun x hx=>(src x hx).2.1)
  have ct:ContDiffOn ℝ ∞ (F.symm:Vec4→Vec4) F.target:=ra.comp (sb.mono (fun x hx=>(tgt x hx).1)) (fun x hx=>(tgt x hx).2)
  have chain(x)(hx:x∈F.source):jacobianMat4 F x=jacobianMat4 b.symm (a x)*jacobianMat4 a x:=
    jacobian_chain ((sa.contDiffAt (a.open_source.mem_nhds (src x hx).1)).differentiableAt (by simp))
      ((rb.contDiffAt (b.open_target.mem_nhds (src x hx).2.1)).differentiableAt (by simp))
  have fp:initialSlice p∈F.source:=by
    change initialSlice p∈a.source ∧ a (initialSlice p)∈b.target ∧ a (initialSlice p)∈W
    rw [(fixA p hp pA).1];exact ⟨pA,bp.2,zW⟩
  refine ⟨F,fp,fun x hx=>sA (src x hx).1,fun x hx=>sB (tgt x hx).1,
    ⟨F.open_source,F.open_target,cs,fun _ h=>F.map_source h,fun x hx=>(jacobian_inverse F cs ct hx).2.2.1,?_⟩,ct,?_⟩
  · intro x hx
    have s:=src x hx
    have raw:=pullback_inverse_chart h₁ a sa ra s.1
    change (jacobianMat4 a x).transpose*A (a x)*jacobianMat4 a x=h₁ x at raw
    rw [eq s.2.2] at raw
    change (jacobianMat4 F x).transpose*h₂ (b.symm (a x))*jacobianMat4 F x=h₁ x
    rw [chain x hx,Matrix.transpose_mul]
    change (jacobianMat4 a x).transpose*((jacobianMat4 b.symm (a x)).transpose*h₂ (b.symm (a x))*jacobianMat4 b.symm (a x))*jacobianMat4 a x=h₁ x at raw
    simpa only [Matrix.mul_assoc] using raw
  · intro y hy yF
    have s:=src _ yF
    have af:=fixA y hy s.1
    have w:=s.2.2
    rw [af.1] at w
    have yB:initialSlice y∈b.source:=(inc w).2.1
    have bf:=fixB y hy yB
    have left:=b.left_inv yB
    rw [bf.1] at left
    have ij:= (jacobian_inverse b sb rb yB).1
    rw [bf.1,bf.2,Matrix.mul_one] at ij
    exact ⟨by change b.symm (a (initialSlice y))=initialSlice y;rw [af.1,left],
      by rw [chain _ yF,af.1,af.2,ij,Matrix.mul_one]⟩

end TruthMines.VacuumTrappedSurfaces.WaveCoordinates
