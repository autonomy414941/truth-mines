module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.PhysicalConsistency

/-! # Lossless L² stability on the common closed slab -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX
set_option maxHeartbeats 1000000 in
/-- The physical L² difference of two perturbed classical solutions obeys
a derivative estimate with no derivative of their difference on the right.
Perturbations are arbitrary genuine additive L² velocities. -/
theorem relative_energy_rate (b:OrthonormalBasis (Fin 3) ℝ X) (T B:ℝ) (b0:0≤B)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0) (sa:∀j,ContDiff ℝ 1 (A j)) (sg:ContDiff ℝ 1 g)
    (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃C:ℝ,1≤C ∧ ∀t:ℝ,|t|≤T→∀(U V:ℝ→Piv) (f h:X→Val) (Fu Fv Eu Ev:Piv),
    ContDiff ℝ 1 f→ContDiff ℝ 1 h→⇑(U t)=ᵐ[volX] f→⇑(V t)=ᵐ[volX] h→
    (∀x,∀j≤1,∀a:Fin j→Fin 3,‖frameJet b f x a‖≤B)→(∀d x,‖fderiv ℝ h x (b d)‖≤B)→
    (∀d,MemLp (fun x=>fderiv ℝ f x (b d)) 2 volX)→(∀d,MemLp (fun x=>fderiv ℝ h x (b d)) 2 volX)→
    ⇑Fu=ᵐ[volX] physicalTransport b A g t f→⇑Fv=ᵐ[volX] physicalTransport b A g t h→
    HasDerivAt U (Fu+Eu) t→HasDerivAt V (Fv+Ev) t→
    ∃r:ℝ,HasDerivAt (fun s=>‖U s-V s‖^2) r t ∧
      |r|≤C*‖U t-V t‖^2+3*(‖Eu‖^2+‖Ev‖^2) := by
  classical
  let K:Set X:=(fun p:((ℝ×X)×Val)=>p.1.2) '' Q
  have ck:IsCompact K:=cq.image (continuous_snd.comp continuous_fst)
  obtain ⟨D,d0,cap⟩:=system_coefficient_cap ck T B 1 A g sa sg
  obtain ⟨P,p0,work⟩:=principal_coefficient_work_bounds (ι:=ι) ck b T D B
  obtain ⟨L,l0,source⟩:=physical_transport_difference (fun j=>b j) A g a₀ Q cq off sa sg B b0
  let C:=3*P+1+3*L^2
  have c1:1≤C:=by dsimp only [C];nlinarith [sq_nonneg L]
  refine ⟨C,c1,fun t ht U V f h Fu Fv Eu Ev sf sh rf rh low slope mf mh rFu rFv du dv=>?_⟩
  let Z:=fun s:ℝ=>U s-V s
  let w:=fun x:X=>f x-h x
  let a:=fun j:Fin 3=>A j ∘ coefficientPhase t f
  have rz:⇑(Z t)=ᵐ[volX] w:=by
    filter_upwards [Lp.coeFn_sub (U t) (V t),rf,rh] with x z u v
    change (U t-V t) x=_;rw [z,Pi.sub_apply,u,v]
  have sw:ContDiff ℝ 1 w:=sf.sub sh
  have wm:MemLp w 2 volX:=(memLp_congr_ae rz).1 (Lp.memLp (Z t))
  let dw:=fun (d:Fin 3) x=>fderiv ℝ w x (b d)
  have ds(d:Fin 3)(x:X):dw d x=fderiv ℝ f x (b d)-fderiv ℝ h x (b d):=by
    have eq:fderiv ℝ w x=fderiv ℝ f x-fderiv ℝ h x:=
      fderiv_sub ((sf.differentiable (by norm_num)).differentiableAt) ((sh.differentiable (by norm_num)).differentiableAt)
    dsimp only [dw];rw [eq];rfl
  have dwm(d:Fin 3):MemLp (dw d) 2 volX:=(memLp_congr_ae (ae_of_all _ fun x=>(ds d x).symm)).1 ((mf d).sub (mh d))
  have fb(x:X)(_:x∈K):‖f x‖≤B:=by
    simpa only [frameJet,iteratedFDeriv_zero_apply] using low x 0 (by decide) (Fin.elim0:Fin 0→Fin 3)
  have ca:=cap t ht f fb
  have wa(d:Fin 3):=work t ht f (A d) (a₀ d) sf (sa d) (fun x hx j hj=>(ca x hx j hj).1 d)
    (fun x _=>low x) (fun x hx=>(off _ (fun z=>hx ⟨coefficientPhase t f x,z,rfl⟩)).1 d)
  let M:=P+∑j,‖a₀ j‖
  have m0:0≤M:=add_nonneg p0 (sum_nonneg (fun _ _=>norm_nonneg _))
  have mb(d:Fin 3)(x:X):‖a d x‖≤M:=(wa d).2.1 x |>.trans (max_le
    (le_add_of_nonneg_right (sum_nonneg (fun _ _=>norm_nonneg _)))
    ((single_le_sum (s:=univ) (f:=fun j=>‖a₀ j‖) (fun _ _=>norm_nonneg _) (mem_univ d)).trans (le_add_of_nonneg_left p0)))
  let z:=fun d=>(dwm d).toLp (dw d)
  obtain ⟨W,wr,_⟩:=bounded_principal_fluxes a (fun d=>(wa d).1.continuous) M m0 mb z dw
    (fun d=>(sw.continuous_fderiv (by norm_num)).clm_apply continuous_const) (fun d=>(dwm d).coeFn_toLp)
  obtain ⟨R,lr,e⟩:=source t (U t) (V t) f h sf sh rf rh slope
  have vals:Fu-Fv=(∑d,W d)+R:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub Fu Fv,Lp.coeFn_add (∑d,W d) R,Lp.coeFn_fun_finsetSum univ W,
      eventually_all.2 (fun d=>(wr d).1),rFu,rFv,e] with x hex ha hs hw hfu hfv ex
    rw [hex,Pi.sub_apply,hfu,hfv,ha,Pi.add_apply,hs]
    simp_rw [hw,ds]
    exact ex
  let forcing:=R+Eu-Ev
  have vel:(Fu+Eu)-(Fv+Ev)=(∑d,W d)+forcing:=by
    calc
      _ = (Fu-Fv)+(Eu-Ev):=by abel
      _ = _:=by rw [vals];dsimp only [forcing];abel
  have dz:HasDerivAt Z ((∑d,W d)+forcing) t:=by rw [←vel];exact du.sub dv
  let I:=ContinuousLinearMap.id ℝ Piv
  obtain ⟨r,rd,rb⟩:=friedrichs_energy_rate (fun d:Fin 3=>b d) I (fun _ _=>rfl) (fun _=>le_rfl)
    a (fun d x=>symA d _) (fun d=>(wa d).1) (fun d=>(wa d).2.2.1) (fun d=>((wa d).2.2.2 d).2)
    (fun _=>P) (fun _=>p0) (fun d=>.of_forall ((wa d).2.2.2 d).1) Z t w rz
    (sw.differentiable (by norm_num)) wm dwm W (fun d=>(wr d).1) forcing dz
  have fe:‖forcing‖^2≤3*(‖R‖^2+‖Eu‖^2+‖Ev‖^2):=by
    simpa only [forcing,sub_eq_add_neg,norm_neg] using three_norm_sq_bound R Eu (-Ev)
  have re:=pow_le_pow_left₀ (norm_nonneg _) lr 2
  rw [mul_pow] at re
  refine ⟨r,rd,rb.trans ?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Z,C]
  nlinarith

/-- Forced Grönwall on a closed two-sided slab: the multiplicative constant is
chosen before the initial energy, forcing defect, and the curve. -/
theorem forced_closed_scalar_bound (δ K:ℝ) (dp:0<δ):
    ∃M:ℝ,0≤M ∧ ∀(Y:ℝ→ℝ) (D ε:ℝ),0≤D→0≤ε→ContinuousOn Y (Icc (-δ) δ)→
      (∀s,0≤Y s)→Y 0≤D→(∀t,|t|<δ→∃r:ℝ,HasDerivAt Y r t ∧ |r|≤K*Y t+ε)→
      ∀t,|t|≤δ→Y t≤M*(D+ε) := by
  let Z:=gronwallBound 1 (K*δ) δ 1
  let M:=max 0 Z
  refine ⟨M,le_max_left _ _,fun Y D ε d0 e0 cy y0 initial h=>?_⟩
  let H:=D+ε
  have h0:0≤H:=add_nonneg d0 e0
  have der(t:ℝ)(ht:|t|<δ):HasDerivAt Y (deriv Y t) t:=by
    obtain ⟨r,dr,_⟩:=h t ht;rwa [dr.deriv]
  have db(t:ℝ)(ht:|t|<δ):‖deriv Y t‖≤K*‖Y t‖+H:=by
    obtain ⟨r,dr,hr⟩:=h t ht
    rw [dr.deriv,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (y0 t)]
    exact hr.trans (add_le_add_right (le_add_of_nonneg_left d0) _)
  have init:‖Y 0‖≤H:=by rw [Real.norm_eq_abs,abs_of_nonneg (y0 0)];exact initial.trans (le_add_of_nonneg_right e0)
  have op:=common_energy_gronwall δ K H H dp Y (deriv Y) der init db
  have scale:gronwallBound H (K*δ) (H*δ) 1=H*Z:=by dsimp only [Z,gronwallBound];split <;> ring
  have ic:closure (Ioo (-δ) δ)=Icc (-δ) δ:=closure_Ioo (by linarith)
  have inside:∀t∈Ioo (-δ) δ,Y t≤M*(D+ε):=fun t tr=>by
    have hh:=op t (abs_lt.2 tr);rw [Real.norm_eq_abs,abs_of_nonneg (y0 t),scale,mul_comm H Z] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  intro t ht
  apply le_on_closure inside (by rw [ic];exact cy) continuousOn_const
  rw [ic];exact abs_le.mp ht

/-- A physical first-order evolution with an additive L² defect. The numerator
is an actual squared velocity residual, not an assumption about its relative
energy or stability. This interface accepts both exact and regularized curves. -/
def IsPerturbedTransport (b:Fin 3→X) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val)
    (g:((ℝ×X)×Val)→Val) (δ B ε:ℝ) (U:ℝ→Piv):Prop:=
  ContinuousOn U (Icc (-δ) δ) ∧ ∀t,|t|≤δ→∃(f:X→Val) (F R:Piv),ContDiff ℝ 1 f ∧ ⇑(U t)=ᵐ[volX] f ∧
    (∀x,∀q≤1,∀a:Fin q→Fin 3,‖frameJet b f x a‖≤B) ∧ (∀d,MemLp (fun x=>fderiv ℝ f x (b d)) 2 volX) ∧
    ⇑F=ᵐ[volX] physicalTransport b A g t f ∧ HasDerivAt U (F+R) t ∧ ‖R‖^2≤ε

/-- One global-in-space two-sided stability constant for all admissible states
and all nonnegative residuals. In particular two exact evolutions in this class
with the same data coincide, and a varying sequence of genuine regularizations
with vanishing defects is Cauchy in L² on the entire common slab. -/
theorem perturbed_stability_on_slab (b:OrthonormalBasis (Fin 3) ℝ X) (δ B:ℝ) (dp:0<δ) (b0:0≤B)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
    (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0)
    (sa:∀j,ContDiff ℝ 1 (A j)) (sg:ContDiff ℝ 1 g) (symA:∀j p,(A j p).toLinearMap.IsSymmetric):
    ∃M:ℝ,0≤M ∧ ∀U V:ℝ→Piv,∀ε η:ℝ,0≤ε→0≤η→IsPerturbedTransport b A g δ B ε U→
      IsPerturbedTransport b A g δ B η V→∀t,|t|≤δ→‖U t-V t‖^2≤M*(‖U 0-V 0‖^2+ε+η) := by
  obtain ⟨K,_,point⟩:=relative_energy_rate (ι:=ι) b δ B b0 A g a₀ Q cq off sa sg symA
  obtain ⟨M,m0,gr⟩:=forced_closed_scalar_bound δ K dp
  refine ⟨3*M,by positivity,fun U V ε η ep hp u v=>?_⟩
  let Y:=fun t:ℝ=>‖U t-V t‖^2
  have cy:ContinuousOn Y (Icc (-δ) δ):=(u.1.sub v.1).norm.pow 2
  have rate(t:ℝ)(tr:|t|<δ):∃r:ℝ,HasDerivAt Y r t ∧ |r|≤K*Y t+3*(ε+η):=by
    obtain ⟨f,F,R,sf,rf,lf,mf,ff,du,er⟩:=u.2 t tr.le
    obtain ⟨h,G,S,sh,rh,lh,mh,fg,dv,es⟩:=v.2 t tr.le
    have slope(d:Fin 3)(x:X):‖fderiv ℝ h x (b d)‖≤B:=by
      simpa only [frameJet,iteratedFDeriv_one_apply] using lh x 1 (by decide) (fun _:Fin 1=>d)
    obtain ⟨r,dr,bound⟩:=point t tr.le U V f h F G R S sf sh rf rh lf slope mf mh ff fg du dv
    exact ⟨r,dr,bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add er es) (by norm_num:0≤(3:ℝ))) _)⟩
  have bound:=gr Y (Y 0) (3*(ε+η)) (sq_nonneg _) (by positivity) cy (fun t=>sq_nonneg _) le_rfl rate
  intro t tr
  exact (bound t tr).trans (by change M*(Y 0+3*(ε+η))≤3*M*(Y 0+ε+η);have eY:0≤Y 0:=sq_nonneg _;nlinarith [mul_nonneg m0 eY])


/-- Every smooth compactly supported initial field supplies every high native
data lift used to construct the approximation sequence. -/
theorem compact_smooth_initial_lifts (b:OrthonormalBasis (Fin 3) ℝ X)
    (f:X→Val) (sf:ContDiff ℝ ∞ f) (supp:HasCompactSupport f):
    ∃u:Piv,⇑u=ᵐ[volX] f ∧ ∀k:ℕ,∃h:ι→H^{(k:ℝ)}(X),∀i,physical k (h i)=embed (coordinate i u) := by
  have m:MemLp f 2 volX:=sf.continuous.memLp_of_hasCompactSupport supp
  let u:=m.toLp f
  have rf:⇑u=ᵐ[volX] f:=m.coeFn_toLp
  refine ⟨u,rf,fun k=>?_⟩
  have jets(q:ℕ)(a:Fin q→Fin 3):MemLp (fun x=>frameJet b f x a) 2 volX:=by
    let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin q=>X) Val (fun i=>b (a i))
    have cont:Continuous (iteratedFDeriv ℝ q f):=sf.continuous_iteratedFDeriv (by simp)
    have mg:MemLp (iteratedFDeriv ℝ q f) 2 volX:=cont.memLp_of_hasCompactSupport (supp.iteratedFDeriv q)
    exact ev.comp_memLp' mg
  obtain ⟨_,_,cap⟩:=native_energy_cap_of_physical_jets (ι:=ι) b k
  obtain ⟨h,lift,_⟩:=cap u f (sf.of_le (by simp)) rf (fun q _=>jets q)
  exact ⟨h,lift⟩
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
