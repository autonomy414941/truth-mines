module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.CommutatorEstimates
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.PhysicalJets
public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanSobolevGraph
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The genuine global forcing of a differentiated quasilinear transport system -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped ContDiff InnerProductSpace SchwartzMap BesselPotentialSpace LineDeriv
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
local notation "CC" => Lp ℂ 2 volX
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem smooth_fixed_frame {q m:ℕ} (b:Fin 3→X) (a:Fin q→Fin 3) (f:X→V)
    (s:ContDiff ℝ (q+m:ℕ) f) : ContDiff ℝ m (fun x=>frameJet b f x a) := by
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin q=>X) V (fun i=>b (a i))
  have sj:ContDiff ℝ m (iteratedFDeriv ℝ q f):=s.iteratedFDeriv_right (by norm_cast;omega)
  exact ev.contDiff.comp sj

private theorem first_frame_eq {q:ℕ} (b:Fin 3→X) (a:Fin (q+1)→Fin 3) (f:X→V)
    (s:ContDiff ℝ (q+1:ℕ) f) (x:X):
    frameJet b f x a=fderiv ℝ (fun y=>frameJet b f y (Fin.tail a)) x (b (a 0)) := by
  have d: DifferentiableAt ℝ (iteratedFDeriv ℝ q f) x:=
    s.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self q)
  exact d.iteratedFDeriv_succ_apply_left'

private theorem two_directions_commute (f:X→V) (s:ContDiff ℝ 2 f) (x e d:X):
    fderiv ℝ (fun y=>fderiv ℝ f y d) x e=fderiv ℝ (fun y=>fderiv ℝ f y e) x d := by
  have sf:ContDiff ℝ 1 (fderiv ℝ f):=(contDiff_succ_iff_fderiv.mp s).2.2
  have a:DifferentiableAt ℝ (fderiv ℝ f) x:=(sf.differentiable (by norm_num)).differentiableAt
  have ev (u v:X):fderiv ℝ (fun y=>fderiv ℝ f y u) x v=fderiv ℝ (fderiv ℝ f) x v u:=by
    let L:=ContinuousLinearMap.apply ℝ V u
    exact congrArg (fun C:X→L[ℝ]V=>C v) ((L.hasFDerivAt.comp x a.hasFDerivAt).fderiv)
  rw [ev,ev]
  exact (s.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d

/-- Schwarz symmetry on C² subjets commutes a constant spatial derivative past an ordered frame
word. -/
theorem directional_frame_commutes (b:Fin 3→X) (e:X) (q:ℕ) (f:X→V)
    (sf:ContDiff ℝ (q+1:ℕ) f) (a:Fin q→Fin 3) (x:X):
    fderiv ℝ (fun y=>frameJet b f y a) x e=frameJet b (fun y=>fderiv ℝ f y e) x a := by
  induction q generalizing f x with
  | zero =>
    have z (F:X→V):(fun y=>frameJet b F y a)=F:=by funext y;simp [frameJet,iteratedFDeriv_zero_apply]
    rw [z]
    simp [frameJet,iteratedFDeriv_zero_apply]
  | succ q ih =>
    let p:=Fin.tail a
    let v:=b (a 0)
    let F:=fun y=>frameJet b f y p
    let g:=fun y=>fderiv ℝ f y e
    have sf1:ContDiff ℝ (q+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.le_succ (q+1))
    have sg:ContDiff ℝ (q+1:ℕ) g:=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
    have sF:ContDiff ℝ 2 F:=smooth_fixed_frame b p f sf
    have e1:(fun y=>frameJet b f y a)=(fun y=>fderiv ℝ F y v):=funext (first_frame_eq b a f sf1)
    have e2:(fun y=>fderiv ℝ F y e)=(fun y=>frameJet b g y p):=funext (ih f sf1 p)
    rw [e1,two_directions_commute F sF x e v,e2]
    exact (first_frame_eq b a g sg x).symm

/-- Compute physical L² energy directly from any almost-everywhere representative. -/
theorem sq_norm_of_rep {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (u:Lp Y 2 volX) {f:X→Y} (rep:⇑u=ᵐ[volX] f):‖u‖^2=∫x,‖f x‖^2 ∂volX := by
  rw [←real_inner_self_eq_norm_sq u,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep] with x h
  rw [h,real_inner_self_eq_norm_sq]

private theorem compact_realize_energy {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (f:X→Y) (cf:Continuous f) (off:∀x∉K,f x=0):
    ∃u:Lp Y 2 volX,⇑u=ᵐ[volX] f ∧ ‖u‖^2=∫x in K,‖f x‖^2 ∂volX := by
  have supp:tsupport f⊆K:=closure_minimal (fun x h=>by by_contra hx; exact h (off x hx)) ck.isClosed
  have m:MemLp f 2 volX:=cf.memLp_of_hasCompactSupport (ck.of_isClosed_subset (isClosed_tsupport _) supp)
  refine ⟨m.toLp f,m.coeFn_toLp,?_⟩
  rw [sq_norm_of_rep _ m.coeFn_toLp,setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=K) (fun x hx=>by rw [off x hx];norm_num)]

/-- The differentiated transport commutator is a global L² remainder at the same energy order even
for a nonzero constant exterior principal part. -/
theorem physical_commutator_source {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (lk:l≤k) (sp:k≤2*l) (T D B:ℝ) (b0:0≤B) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(f:X→V) (g:((ℝ×X)×V)→V→L[ℝ]Y),
      ContDiff ℝ (k+1:ℕ) f→ContDiff ℝ k g→
      PhaseSymbolBound K t f g k D→
      FrameBoundOn K b f l B→∀E:ℝ,0≤E→
      FrameEnergyBoundOn K b f k E→
      ∀a₀:V→L[ℝ]Y,(∀x∉K,g (coefficientPhase t f x)=a₀)→∀d:Fin 3,∀a:Fin k→Fin 3,
      let A:=g ∘ coefficientPhase t f
      let v:=fun y=>fderiv ℝ f y (b d)
      ∃R:Lp Y 2 volX,⇑R=ᵐ[volX] (fun x=>frameJet b (fun y=>A y (v y)) x a-
        A x (fderiv ℝ (fun z=>frameJet b f z a) x (b d))) ∧ ‖R‖^2≤C*(1+E) := by
  classical
  obtain ⟨C,c0,bound⟩:=quasilinear_transport_remainder (V:=V) (W:=Y) ck b k l lk sp T D B b0
  refine ⟨C,c0,fun t ht f g sf sg out low E e0 high a₀ off d a=>?_⟩
  let A:=g ∘ coefficientPhase t f
  let v:=fun y=>fderiv ℝ f y (b d)
  let dirs:=fun i=>b (a i)
  let Q:=fun x=>iteratedFDeriv ℝ k (fun y=>A y (v y)) x-
    (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)
  let F:=fun x=>(Q x) dirs
  have fk:ContDiff ℝ k f:=sf.of_le (by exact_mod_cast Nat.le_succ k)
  have phase:ContDiff ℝ k (coefficientPhase t f):=(contDiff_const.prodMk contDiff_id).prodMk fk
  have sa:ContDiff ℝ k A:=sg.comp phase
  have sv:ContDiff ℝ k v:=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
  have cv:Continuous (iteratedFDeriv ℝ k v):=sv.continuous_iteratedFDeriv le_rfl
  have ca:Continuous (fun x=>(A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)):=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _:Fin k=>X) V Y).continuous.comp sa.continuous).clm_apply cv
  have cq:Continuous Q:=((sa.clm_apply sv).continuous_iteratedFDeriv le_rfl).sub ca
  have cf:Continuous F:=(ContinuousMultilinearMap.apply ℝ (fun _:Fin k=>X) Y dirs).continuous.comp cq
  have fout(x:X)(hx:x∉K):F x=0:=by
    have ex:Q x=0:=exact_commutator_off_compact ck k A a₀ v sv off x hx
    simp only [F,ex,zero_apply]
  obtain ⟨R,rep,energy⟩:=compact_realize_energy ck F cf fout
  have eqn(x:X):F x=frameJet b (fun y=>A y (v y)) x a-A x (fderiv ℝ (fun z=>frameJet b f z a) x (b d)):=by
    rw [directional_frame_commutes b (b d) k f sf a x]
    rfl
  refine ⟨R,rep.trans (ae_of_all _ eqn),?_⟩
  have pt(x:X):‖F x‖≤‖Q x‖:=by
    simpa only [F,dirs,b.orthonormal.norm_eq_one,prod_const_one,mul_one] using (Q x).le_opNorm dirs
  rw [energy]
  have im:IntegrableOn (fun x=>‖F x‖^2) K volX:=(cf.norm.pow 2).continuousOn.integrableOn_compact ck
  have qm:IntegrableOn (fun x=>‖Q x‖^2) K volX:=(cq.norm.pow 2).continuousOn.integrableOn_compact ck
  exact (setIntegral_mono_on im qm ck.measurableSet (fun x _=>pow_le_pow_left₀ (norm_nonneg _) (pt x) 2)).trans
    (bound t ht f g sf sg out low E e0 high d)

/-- The actual differentiated lower-order source is a global L² field controlled by the same top
energy. -/
theorem physical_lower_order_source {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (lk:l≤k) (sharp:k<2*(l+1)) (T D B:ℝ) (d0:0≤D) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(f:X→V) (g:((ℝ×X)×V)→Y),
      ContDiff ℝ k f→ContDiff ℝ k g→PhaseSymbolBound K t f g k D→
      FrameBoundOn K b f l B→∀E:ℝ,0≤E→
      FrameEnergyBoundOn K b f k E→
      (∀x∉K,g (coefficientPhase t f x)=0)→∀a:Fin k→Fin 3,
      ∃R:Lp Y 2 volX,⇑R=ᵐ[volX] (fun x=>frameJet b (g ∘ coefficientPhase t f) x a) ∧
        ‖R‖^2≤C*(1+E) := by
  obtain ⟨C,c0,bound⟩:=coefficient_phase_energy (V:=V) (W:=Y) ck b k l sharp lk T D B d0
  refine ⟨C,c0,fun t ht f g sf sg out low E e0 high off a=>?_⟩
  let Bf:=g ∘ coefficientPhase t f
  let F:=fun x=>frameJet b Bf x a
  have fp:ContDiff ℝ k (coefficientPhase t f):=(contDiff_const.prodMk contDiff_id).prodMk sf
  have Cb:ContDiff ℝ k Bf:=sg.comp fp
  have cf:Continuous F:=by
    have cd:=Cb.continuous_iteratedFDeriv (m:=k) le_rfl
    exact (ContinuousMultilinearMap.apply ℝ (fun _:Fin k=>X) Y (fun i=>b (a i))).continuous.comp cd
  have z(x:X)(hx:x∉K):F x=0:=by
    have loc:Bf=ᶠ[nhds x] (fun _=>0):=by
      filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact off y hy
    have ee:= (loc.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds
    simp [F,frameJet,ee]
  obtain ⟨R,r,energy⟩:=compact_realize_energy ck F cf z
  exact ⟨R,r,energy.trans_le (bound t ht f g sf sg out low E e0 high a)⟩

/-- The differentiated physical rate equals its three symmetric principal terms plus one lossless
global L² remainder. -/
theorem transport_source_decomposition {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (lk:l≤k) (sp:k≤2*l) (T D B:ℝ) (d0:0≤D) (b0:0≤B) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(f:X→V) (G:Fin 3→((ℝ×X)×V)→V→L[ℝ]Y) (g:((ℝ×X)×V)→Y),
    ContDiff ℝ (k+1:ℕ) f→(∀d,ContDiff ℝ k (G d))→ContDiff ℝ k g→
    (∀x∈K,∀j≤k,(∀d,‖iteratedFDeriv ℝ j (G d) (coefficientPhase t f x)‖≤D) ∧
      ‖iteratedFDeriv ℝ j g (coefficientPhase t f x)‖≤D)→
    FrameBoundOn K b f l B→∀E:ℝ,0≤E→
    FrameEnergyBoundOn K b f k E→
    ∀a₀:Fin 3→V→L[ℝ]Y,(∀x∉K,(∀d,G d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0)→
    ∀a:Fin k→Fin 3,let A:=fun d=>G d ∘ coefficientPhase t f
                    let rhs:=fun y=>(∑d:Fin 3,A d y (fderiv ℝ f y (b d)))+g (coefficientPhase t f y)
                    let w:=fun z=>frameJet b f z a
                    ∃R:Lp Y 2 volX,⇑R=ᵐ[volX] (fun x=>frameJet b rhs x a-
                      ∑d:Fin 3,A d x (fderiv ℝ w x (b d))) ∧ ‖R‖^2≤C*(1+E) := by
  classical
  obtain ⟨C,c0,tr⟩:=physical_commutator_source (V:=V) (Y:=Y) ck b k l lk sp T D B b0
  obtain ⟨C',c0',so⟩:=physical_lower_order_source (V:=V) (Y:=Y) ck b k l lk (by omega) T D B d0
  refine ⟨2*(9*C+C'),by positivity,fun t ht f G g sf sG sg out low E e0 high A₀ off a=>?_⟩
  let A:=fun d=>G d ∘ coefficientPhase t f
  let v:=fun (d:Fin 3) y=>fderiv ℝ f y (b d)
  let F:=fun d y=>A d y (v d y)
  let p:=g ∘ coefficientPhase t f
  let w:=fun x=>frameJet b f x a
  let J:=fun d x=>A d x (fderiv ℝ w x (b d))
  let rhs:=fun y=>(∑d:Fin 3,F d y)+p y
  have fk:ContDiff ℝ k f:=sf.of_le (by exact_mod_cast Nat.le_succ k)
  have phase:ContDiff ℝ k (coefficientPhase t f):=(contDiff_const.prodMk contDiff_id).prodMk fk
  have sv(d:Fin 3):ContDiff ℝ k (v d):=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
  have cF(d:Fin 3):ContDiff ℝ k (F d):=((sG d).comp phase).clm_apply (sv d)
  have ps:ContDiff ℝ k p:=sg.comp phase
  choose R hR boundR using fun d:Fin 3=>tr t ht f (G d) sf (sG d)
    (fun x hx j hj=>(out x hx j hj).1 d) low E e0 high (A₀ d) (fun x hx=>(off x hx).1 d) d a
  obtain ⟨P,hP,boundP⟩:=so t ht f g fk sg (fun x hx j hj=>(out x hx j hj).2) low E e0 high (fun x hx=>(off x hx).2) a
  let total: Lp Y 2 volX:=(∑d,R d)+P
  have eSum(x:X):frameJet b rhs x a=(∑d,frameJet b (F d) x a)+frameJet b p x a:=by
    let H:=fun y=>∑d:Fin 3,F d y
    have sr:ContDiff ℝ k H:=ContDiff.sum (fun d _=>cF d)
    unfold frameJet
    change iteratedFDeriv ℝ k (H+p) x _=_
    rw [iteratedFDeriv_add_apply sr.contDiffAt ps.contDiffAt]
    have es:iteratedFDeriv ℝ k H x=∑d:Fin 3,iteratedFDeriv ℝ k (F d) x:=
      iteratedFDeriv_fun_sum_apply (fun d _=>(cF d).contDiffAt)
    rw [es]
    simp only [add_apply,_root_.sum_apply]
  refine ⟨total,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (∑d,R d) P,Lp.coeFn_finsetSum univ R,hP,eventually_all.2 hR] with x add s hp rs
    change ((∑d,R d)+P) x=frameJet b rhs x a-∑d,J d x
    change ((∑d,R d)+P) x=(∑d,R d) x+P x at add
    change (∑d,R d) x=∑d,R d x at s
    rw [add,s,hp,eSum]
    have dir(d:Fin 3):R d x=frameJet b (F d) x a-J d x:=rs d
    simp_rw [dir]
    rw [Finset.sum_sub_distrib]
    abel
  · have tri:‖total‖≤(∑d,‖R d‖)+‖P‖:=(norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    have sm:(∑d,‖R d‖^2)≤3*(C*(1+E)):=by
      have s:=sum_le_sum (s:=(univ:Finset (Fin 3))) fun d _=>boundR d
      simpa using s
    have sq:(∑d,‖R d‖)^2≤3*(∑d,‖R d‖^2):=by simpa using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun d:Fin 3=>‖R d‖))
    have hsum:(∑d,‖R d‖)^2≤9*(C*(1+E)):=by linarith
    calc
      _ ≤ ((∑d,‖R d‖)+‖P‖)^2:=pow_le_pow_left₀ (norm_nonneg _) tri 2
      _ ≤ 2*((∑d,‖R d‖)^2+‖P‖^2):=by nlinarith [sq_nonneg ((∑d,‖R d‖)-‖P‖)]
      _ ≤ 2*(9*(C*(1+E))+C'*(1+E)):=by linarith
      _ = _:=by ring

/-- A smooth compact perturbation preserves the finite physical L² jet graph. -/
theorem compact_background_jet_memLp {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (b:Fin 3→X) (k:ℕ) (F G:X→Y)
    (sF:ContDiff ℝ k F) (sG:ContDiff ℝ k G) (off:∀x∉K,F x=G x)
    (bg:SquareIntegrableJets b G k):
    SquareIntegrableJets b F k := by
  intro j hj a
  let d:=fun x=>frameJet b F x a-frameJet b G x a
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>X) Y (fun i=>b (a i))
  have jj:(j:ℕ∞ω)≤k:=by exact_mod_cast hj
  have cd:Continuous d:=(ev.continuous.comp (sF.continuous_iteratedFDeriv jj)).sub
    (ev.continuous.comp (sG.continuous_iteratedFDeriv jj))
  have outside(x:X)(hx:x∉K):d x=0:=by
    have loc:F=ᶠ[nhds x] G:=by
      filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact off y hy
    have e:iteratedFDeriv ℝ j F x=iteratedFDeriv ℝ j G x:=(loc.iteratedFDeriv (𝕜:=ℝ) j).self_of_nhds
    simp [d,frameJet,e]
  have hs:HasCompactSupport d:=ck.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x h=>by by_contra hx;exact h (outside x hx)) ck.isClosed)
  have md:MemLp d 2 volX:=cd.memLp_of_hasCompactSupport hs
  have r:=md.add (bg j hj a)
  convert r using 1
  funext x
  simp [d]

/-- The raw forcing has all required L² jets: outside a compact set it is a constant linear
combination of actual state derivatives. -/
theorem spatial_transport_jet_memLp {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K:Set X} (ck:IsCompact K) (b:Fin 3→X) (k:ℕ) (f:X→V)
    (A:Fin 3→X→V→L[ℝ]Y) (g:X→Y) (G:Fin 3→V→L[ℝ]Y)
    (sf:ContDiff ℝ (k+1:ℕ) f) (sa:∀d,ContDiff ℝ k (A d)) (sg:ContDiff ℝ k g)
    (off:∀x∉K,(∀d,A d x=G d) ∧ g x=0)
    (jets:SquareIntegrableJets b f (k+1)):
    SquareIntegrableJets b (fun y=>(∑d:Fin 3,A d y (fderiv ℝ f y (b d)))+g y) k := by
  let v:=fun (d:Fin 3) y=>fderiv ℝ f y (b d)
  let raw:=fun y=>(∑d:Fin 3,A d y (v d y))+g y
  let bg:=fun y=>∑d:Fin 3,G d (v d y)
  have sv(d:Fin 3):ContDiff ℝ k (v d):=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
  have sr:ContDiff ℝ k raw:=(ContDiff.sum (fun d _=>(sa d).clm_apply (sv d))).add sg
  have sb:ContDiff ℝ k bg:=ContDiff.sum (fun d _=>(G d).contDiff.comp (sv d))
  apply compact_background_jet_memLp ck b k raw bg sr sb
  · intro x hx
    simp only [raw,bg,(off x hx).1,(off x hx).2,add_zero]
  · intro j hj a
    have sj:ContDiff ℝ (j+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.succ_le_succ hj)
    have ev (x:X):frameJet b bg x a=∑d:Fin 3,(G d) (frameJet b f x (Fin.snoc a d)):=by
      have ps:∀d:Fin 3,ContDiffAt ℝ j ((G d) ∘ v d) x:=fun d=>((G d).contDiff.comp (sv d)).contDiffAt.of_le (by exact_mod_cast hj)
      have ds:iteratedFDeriv ℝ j bg x=(∑d:Fin 3,iteratedFDeriv ℝ j ((G d) ∘ v d) x):=
        iteratedFDeriv_fun_sum_apply (u:=(univ:Finset (Fin 3))) (f:=fun d=>(G d) ∘ v d) (fun d _=>ps d)
      unfold frameJet
      rw [ds]
      rw [_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro d _
      rw [(G d).iteratedFDeriv_comp_left ((sv d).contDiffAt.of_le (by exact_mod_cast hj)) le_rfl]
      exact congrArg (G d) (differentiated_frameJet b d j f sj x a)
    have each(d:Fin 3):MemLp (fun x=>(G d) (frameJet b f x (Fin.snoc a d))) 2 volX:=
      (G d).comp_memLp' (jets (j+1) (Nat.succ_le_succ hj) (Fin.snoc a d))
    rw [show (fun x=>frameJet b bg x a)=(fun x=>∑d:Fin 3,(G d) (frameJet b f x (Fin.snoc a d))) from funext ev]
    exact memLp_finsetSum' univ (fun d _=>each d)

/-- A Cᵏ field whose physical frame jets through k lie in L² belongs to the native Hᵏ. -/
theorem sobolev_of_finite_physical_graph (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ)
    (f:X→ℂ) (m:CC) (sf:ContDiff ℝ k f) (r:⇑m=ᵐ[volX] f)
    (jets:SquareIntegrableJets b f k):
    (m:𝓢'(X,ℂ)).MemSobolev (k:ℝ) 2 := by
  induction k generalizing f m with
  | zero => simpa only [Nat.cast_zero] using (memSobolev_zero_iff.mpr ⟨m,rfl⟩ : (m:𝓢'(X,ℂ)).MemSobolev 0 2)
  | succ k ih =>
    have fk:ContDiff ℝ k f:=sf.of_le (by exact_mod_cast Nat.le_succ k)
    have lower: (m:𝓢'(X,ℂ)).MemSobolev (k:ℝ) 2:=ih f m fk r (fun j hj=>jets j (hj.trans (Nat.le_succ k)))
    rw [Nat.cast_succ]
    apply (Variational.EuclideanWave.memSobolev_gradient_iff b (k:ℝ) (m:𝓢'(X,ℂ))).2
    refine ⟨lower,fun i=>?_⟩
    let g:=fun y=>fderiv ℝ f y (b i)
    have sg:ContDiff ℝ k g:=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
    have gj (j:ℕ) (hj:j≤k) (a:Fin j→Fin 3):MemLp (fun x=>frameJet b g x a) 2 volX:=by
      have sj:ContDiff ℝ (j+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.succ_le_succ hj)
      have eqn:(fun x=>frameJet b g x a)=(fun x=>frameJet b f x (Fin.snoc a i)):=funext (fun x=>differentiated_frameJet b i j f sj x a)
      rw [eqn]
      exact jets (j+1) (Nat.succ_le_succ hj) _
    have gm:MemLp g 2 volX:=by
      have h:=gj 0 (Nat.zero_le k) (fun a=>Fin.elim0 a)
      simpa only [frameJet,iteratedFDeriv_zero_apply] using h
    let n:=gm.toLp g
    have eqn:∂_{b i} (m:𝓢'(X,ℂ))=(n:𝓢'(X,ℂ)):=physical_distribution_derivative f
      (sf.differentiable (by simp)) (b i) m n r gm.coeFn_toLp
    rw [eqn]
    exact ih g n sg gm.coeFn_toLp gj

section RegularizedWords
variable {ι:Type*} [Fintype ι]
local notation "Piv" => Lp (EuclideanSpace ℝ ι) 2 volX

private theorem strict_subjet_has_one {q k:ℕ} (qk:q<k) (a:Fin q→X)
    (w:Native k) (m:CC) (eq:(m:𝓢'(X,ℂ))=∂^{a} w.toDistr) :
    ∃v:Native 1,physical 1 v=m := by
  obtain ⟨N,act⟩:=Sobolev.bounded_native_jet (k:ℝ) a
  have le: (1:ℝ)≤(k:ℝ)-(q:ℝ):=by
    have h:((q:ℝ)+1)≤(k:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt qk)
    linarith
  have aeq:(m:𝓢'(X,ℂ))=(N w).toDistr:=eq.trans (act w).symm
  have hm:(m:𝓢'(X,ℂ)).MemSobolev 1 2:=aeq.symm ▸ (N w).memSobolev_toDistr.mono le
  have hm':(m:𝓢'(X,ℂ)).MemSobolev ((1:ℕ):ℝ) 2:=by simpa only [Nat.cast_one] using hm
  refine ⟨hm'.toBesselPotentialSpace,?_⟩
  apply phys_injective
  change (physical 1 hm'.toBesselPotentialSpace:𝓢'(X,ℂ))=(m:𝓢'(X,ℂ))
  rw [physical_toDistr,hm'.toBesselPotentialSpace_toDistr]

/-- Weak first-derivative commutation extends to every ordered physical derivative for which the
lower graph exists. -/
theorem regularizer_commutes_ordered_physical (b:Fin 3→X) (k:ℕ) (S:Piv→L[ℝ]Piv)
    (comm:CommutesWeak S)
    (u:Piv) (nat:∀i:ι,∃w:Native k,physical k w=coordL2 i u)
    (Z:∀q:ℕ,q≤k→(Fin q→Fin 3)→Piv)
    (z0:∀a:Fin 0→Fin 3,Z 0 (Nat.zero_le k) a=u)
    (rep:∀q (hq:q≤k) (a:Fin q→Fin 3) i,
      (coordDistr i (Z q hq a))=∂^{fun j=>b (a j)} (coordDistr i u)) :
    ∀q (hq:q≤k) (a:Fin q→Fin 3) i,
      ∂^{fun j=>b (a j)} (coordDistr i (S u))=(coordDistr i (S (Z q hq a))) := by
  intro q
  induction q with
  | zero =>
    intro h0 a i
    rw [z0,LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ q ih =>
    intro hk a i
    let z:=Fin.tail a
    have qk:q<k:=by omega
    let v:=Z q qk.le z
    let v':=Z (q+1) hk a
    have dz:∂_{b (a 0)} (coordDistr i v)=(coordDistr i v'):=by
      rw [show (coordDistr i v)=_ from rep q qk.le z i,
        show (coordDistr i v')=_ from rep (q+1) hk a i,
        LineDeriv.iteratedLineDerivOp_succ_left]
      rfl
    obtain ⟨w,pw⟩:=nat i
    have dv:(coordDistr i v)=∂^{fun j=>b (z j)} w.toDistr:=by
      rw [←physical_toDistr k w,pw]
      exact rep q qk.le z i
    obtain ⟨w',p'⟩:=strict_subjet_has_one qk _ w _ dv
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    change ∂_{b (a 0)} (∂^{fun j=>b (z j)} (coordDistr i (S u)))=_
    rw [ih qk.le z i]
    exact comm v v' i _ w' p' dz
end RegularizedWords

/-- Integration by parts identifies each represented classical L² frame jet with its tempered
distribution derivative. -/
theorem finite_physical_distribution_word (b:Fin 3→X) (k:ℕ) (f:X→ℂ) (u:CC)
    (sf:ContDiff ℝ k f) (ru:⇑u=ᵐ[volX] f)
    (jets:SquareIntegrableJets b f k):
    ∀q≤k,∀a:Fin q→Fin 3,∀v:CC,⇑v=ᵐ[volX] (fun x=>frameJet b f x a)→
      (v:𝓢'(X,ℂ))=∂^{fun j=>b (a j)} (u:𝓢'(X,ℂ)) := by
  intro q
  induction q with
  | zero =>
    intro _ a v rep
    have z:v=u:=by
      apply Lp.ext
      exact (by simpa only [frameJet,iteratedFDeriv_zero_apply] using rep:⇑v=ᵐ[volX] f).trans ru.symm
    rw [z,LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ q ih =>
    intro hk a v rep
    let tail:=Fin.tail a
    let G:=fun x=>frameJet b f x tail
    have qk:q≤k:=by omega
    have sq:ContDiff ℝ (q+1:ℕ) f:=sf.of_le (by exact_mod_cast hk)
    have mg:MemLp G 2 volX:=jets q qk tail
    let z:=mg.toLp G
    have rz:⇑z=ᵐ[volX] G:=mg.coeFn_toLp
    have dG:Differentiable ℝ G:=(smooth_fixed_frame b tail f sq).differentiable (by norm_num)
    have rz':⇑v=ᵐ[volX] (fun x=>fderiv ℝ G x (b (a 0))):=rep.trans (ae_of_all _ (first_frame_eq b a f sq))
    have deriv:=physical_distribution_derivative G dG (b (a 0)) z v rz rz'
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    change _=∂_{b (a 0)} (∂^{fun j=>b (tail j)} (u:𝓢'(X,ℂ)))
    rw [←ih qk tail z rz]
    exact deriv.symm

/-- Construct the actual complex Sobolev lifts and ordered L² derivative fields of a real finite-
component system. -/
theorem classical_system_native_graph {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ)
    (u:Lp (EuclideanSpace ℝ ι) 2 volX) (f:X→EuclideanSpace ℝ ι) (sf:ContDiff ℝ k f)
    (rep:⇑u=ᵐ[volX] f)
    (jets:SquareIntegrableJets b f k):
    ∃Z:∀q:ℕ,q≤k→(Fin q→Fin 3)→Lp (EuclideanSpace ℝ ι) 2 volX,
      (∀a:Fin 0→Fin 3,Z 0 (Nat.zero_le k) a=u) ∧
      (∀q (hq:q≤k) a,⇑(Z q hq a)=ᵐ[volX] fun x=>frameJet b f x a) ∧
      (∀i:ι,∃w:Native k,physical k w=coordL2 i u) ∧
      ∀q (hq:q≤k) (a:Fin q→Fin 3) i,(coordDistr i (Z q hq a))=
        ∂^{fun j=>b (a j)} (coordDistr i u) := by
  let Z:=fun (q:ℕ) (hk:q≤k) (a:Fin q→Fin 3)=>(jets q hk a).toLp (fun x=>frameJet b f x a)
  have Zr(q:ℕ)(hk:q≤k)(a:Fin q→Fin 3):⇑(Z q hk a)=ᵐ[volX] fun x=>frameJet b f x a:=(jets q hk a).coeFn_toLp
  let L:=fun i:ι=>Complex.ofRealCLM.comp (EuclideanSpace.proj i:EuclideanSpace ℝ ι→L[ℝ]ℝ)
  have cs(i:ι):ContDiff ℝ k (L i ∘ f):=(L i).contDiff.comp sf
  have cv(q:ℕ)(hq:q≤k)(a:Fin q→Fin 3)(i:ι)(x:X):
      frameJet b (L i ∘ f) x a=L i (frameJet b f x a):=by
    unfold frameJet
    rw [(L i).iteratedFDeriv_comp_left (sf.contDiffAt.of_le (by exact_mod_cast hq)) le_rfl]
    rfl
  have cj(i:ι)(q:ℕ)(hq:q≤k)(a:Fin q→Fin 3): MemLp (fun x=>frameJet b (L i ∘ f) x a) 2 volX:=by
    rw [show (fun x=>frameJet b (L i ∘ f) x a)=(L i) ∘ (fun x=>frameJet b f x a) from funext (cv q hq a i)]
    exact (L i).comp_memLp' (jets q hq a)
  have input(i:ι):⇑(coordL2 i u)=ᵐ[volX] L i ∘ f:=
    (embed_coordinate_ae i u).trans (rep.fun_comp (L i))
  have nat(i:ι):∃w:Native k,physical k w=coordL2 i u:=by
    have h:=sobolev_of_finite_physical_graph b k (L i ∘ f) _ (cs i) (input i) (cj i)
    refine ⟨h.toBesselPotentialSpace,?_⟩
    apply phys_injective
    change (physical k h.toBesselPotentialSpace:𝓢'(X,ℂ))=(coordDistr i u)
    rw [physical_toDistr,h.toBesselPotentialSpace_toDistr]
  refine ⟨Z,fun a=>?_,Zr,nat,fun q hq a i=>?_⟩
  · apply Lp.ext
    exact (by simpa only [frameJet,iteratedFDeriv_zero_apply] using (Zr 0 (Nat.zero_le k) a):⇑(Z 0 (Nat.zero_le k) a)=ᵐ[volX] f).trans rep.symm
  · apply finite_physical_distribution_word b k (L i ∘ f) _ (cs i) (input i) (cj i) q hq a
    exact ((embed_coordinate_ae i (Z q hq a)).trans ((Zr q hq a).fun_comp (L i))).trans
      (ae_of_all _ fun x=>(cv q hq a i x).symm)

/-- The regularizer commutes with every physical word in the unsmoothed forcing for which the
finite jet graph is in L². -/
theorem regularizer_commutes_classical_system {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ)
    (S:Lp (EuclideanSpace ℝ ι) 2 volX→L[ℝ]Lp (EuclideanSpace ℝ ι) 2 volX)
    (comm:CommutesWeak S)
    (u:Lp (EuclideanSpace ℝ ι) 2 volX) (f:X→EuclideanSpace ℝ ι) (sf:ContDiff ℝ k f)
    (rep:⇑u=ᵐ[volX] f)
    (jets:SquareIntegrableJets b f k):
    ∃Z:∀q:ℕ,q≤k→(Fin q→Fin 3)→Lp (EuclideanSpace ℝ ι) 2 volX,
      (∀q (hq:q≤k) a,⇑(Z q hq a)=ᵐ[volX] fun x=>frameJet b f x a) ∧
      ∀q (hq:q≤k) (a:Fin q→Fin 3) i, ∂^{fun j=>b (a j)} (coordDistr i (S u))=
        (coordDistr i (S (Z q hq a))) := by
  obtain ⟨Z,z0,repZ,native,raw⟩:=classical_system_native_graph b k u f sf rep jets
  exact ⟨Z,repZ,regularizer_commutes_ordered_physical b k S comm u native Z z0 raw⟩

/-- Each smoothed jet is the same contraction of the unsmoothed jet, so its energy cannot
increase. -/
theorem regularized_ordered_jets_contract {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ)
    (S:Lp (EuclideanSpace ℝ ι) 2 volX→L[ℝ]Lp (EuclideanSpace ℝ ι) 2 volX)
    (con:∀z,‖S z‖≤‖z‖)
    (comm:CommutesWeak S)
    (u:Lp (EuclideanSpace ℝ ι) 2 volX) (f g:X→EuclideanSpace ℝ ι) (sf:ContDiff ℝ k f) (sg:ContDiff ℝ k g)
    (rep:⇑u=ᵐ[volX] f) (repg:⇑(S u)=ᵐ[volX] g)
    (jf:SquareIntegrableJets b f k)
    (jg:SquareIntegrableJets b g k):
    ∀q≤k,∀a:Fin q→Fin 3,∀(p:Lp (EuclideanSpace ℝ ι) 2 volX),
      ⇑p=ᵐ[volX] (fun x=>frameJet b f x a)→
      ⇑(S p)=ᵐ[volX] (fun x=>frameJet b g x a) ∧
      (∫x,‖frameJet b g x a‖^2 ∂volX)≤‖p‖^2 := by
  obtain ⟨Z,zr,sc⟩:=regularizer_commutes_classical_system b k S comm u f sf rep jf
  obtain ⟨Y,_,yr,_,raw⟩:=classical_system_native_graph b k (S u) g sg repg jg
  intro q hq a p rp
  have pz:p=Z q hq a:=Lp.ext (rp.trans (zr q hq a).symm)
  have equal:S p=Y q hq a:=eq_of_coordinate_distributions _ _ (fun i=>by
    rw [pz,←sc q hq a i,raw q hq a i])
  have r:⇑(S p)=ᵐ[volX] (fun x=>frameJet b g x a):=by rw [equal];exact yr q hq a
  refine ⟨r,?_⟩
  calc
    _ = ‖S p‖^2:=(sq_norm_of_rep _ r).symm
    _ ≤ _:=pow_le_pow_left₀ (norm_nonneg _) (con p) 2

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
