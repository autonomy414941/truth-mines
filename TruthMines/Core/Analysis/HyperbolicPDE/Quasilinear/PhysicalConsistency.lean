module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.TransportComparison

/-! # L² consistency of nonlinear Friedrichs velocities -/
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
/-- Actual, nonregularized spatial differential operator on a classical field.
The packed approximation agrees with this operator evaluated at the smoothed
field by `packed_rate_is_classical`. -/
def physicalTransport (b:Fin 3→X) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val)
    (g:((ℝ×X)×Val)→Val) (t:ℝ) (f:X→Val) (x:X):Val:=
  (∑j:Fin 3,A j (coefficientPhase t f x) (fderiv ℝ f x (b j)))+g (coefficientPhase t f x)

set_option maxHeartbeats 1400000 in
/-- On an H⁵-bounded set, each actual nonlinear Friedrichs velocity differs
from the *unsmoothed* quasilinear differential operator on its own state by
O(ε) in physical L². Here ε is exactly the physical native-H¹ smoothing defect,
which is bounded by (N+2)hK for the constructed family. No flux smoothness,
forcing defect, or strong convergence is assumed. -/
theorem friedrichs_velocity_consistency (b:OrthonormalBasis (Fin 3) ℝ X) (T E:ℝ) (e0:0≤E)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀j,A j p=a₀ j) ∧ g p=0) (sa:∀j,ContDiff ℝ 1 (A j)) (sg:ContDiff ℝ 1 g):
    ∃C:ℝ,0≤C ∧ ∀(S:Piv→L[ℝ]Piv) (ε:ℝ),0≤ε→(∀z,‖S z‖≤‖z‖)→
    (∀(u v:Piv) (i:ι) (e:X) (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ∂_{e} (embed (coordinate i u):𝓢'(X,ℂ))=(embed (coordinate i v):𝓢'(X,ℂ))→
      ∂_{e} (embed (coordinate i (S u)):𝓢'(X,ℂ))=(embed (coordinate i (S v)):𝓢'(X,ℂ)))→
    (∀u i (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ‖coordinate i u-coordinate i (S u)‖≤ε*‖w‖)→∀N:ℕ,5≤N→∀t:ℝ,|t|≤T→
    ∀(u G:Piv) (p:Lp (EuclideanSpace ℝ (Option (Fin 3)×ι)) 2 volX)
      (h h':ι→H^{((N+2:ℕ):ℝ)}(X)) (f:X→Val),Continuous f→⇑u=ᵐ[volX] f→
      (∀i,physical (N+2) (h i)=embed (coordinate i u))→(∀i,physical (N+2) (h' i)=embed (coordinate i (S u)))→
      (∀i,coordinate (none,i) p=coordinate i (S u))→
      (∀d i,(embed (coordinate (some d,i) p):𝓢'(X,ℂ))=∂_{b d} (embed (coordinate i (S u)):𝓢'(X,ℂ)))→
      (⇑G=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),p x))→frameEnergy b f 5≤E→
      ∃W:Piv,⇑W=ᵐ[volX] physicalTransport b A g t f ∧ ‖S G-W‖^2≤ε^2*C := by
  classical
  obtain ⟨B,b0,lower⟩:=base_pointwise_ceiling (ι:=ι) b E e0
  let K:Set X:=(fun p:((ℝ×X)×Val)=>p.1.2) '' Q
  have ck:IsCompact K:=cq.image (continuous_snd.comp continuous_fst)
  obtain ⟨H,h0,rawEnergy⟩:=transport_first_energy_bound ck b T B b0 A g a₀ sa sg
  obtain ⟨F,f0,defect⟩:=smoothing_defect_by_first_energy (ι:=ι) b
  obtain ⟨J,j0,jerr⟩:=first_jet_smoothing_defect (ι:=ι) b
  obtain ⟨L,l0,diff⟩:=physical_transport_difference (fun d=>b d) A g a₀ Q cq off sa sg B b0
  choose B' bp globalCap more using (fun d=>compact_coefficient_global (A d) (sa d) (a₀ d) Q cq (fun p hp=>(off p hp).1 d))
  let M:=∑d,B' d
  have m0:0≤M:=sum_nonneg (fun d _=>bp d)
  have cap(d:Fin 3)(p:((ℝ×X)×Val)):‖A d p‖≤M:=(globalCap d p).trans
    (single_le_sum (s:=univ) (f:=B') (fun j _=>bp j) (mem_univ d))
  let c₀:=F*H*(1+E)
  let c₁:=9*M^2*J*E
  let c₂:=L^2*J*E
  refine ⟨3*(c₀+c₁+c₂),by dsimp only [c₀,c₁,c₂];positivity,fun S ε ep con comm approx N n5 t ht u G p h h' f cf rf hu hS val derivs raw energy=>?_⟩
  obtain ⟨sf,mf⟩:=physical_graph_of_high_lift b N u h f cf rf hu
  obtain ⟨w,sw,rw',_⟩:=native_vector_representative b N (S u) h' hS
  obtain ⟨_,mw⟩:=physical_graph_of_high_lift b N (S u) h' w sw.continuous rw' hS
  have fk:ContDiff ℝ 5 f:=sf.of_le (by exact_mod_cast n5)
  have wk:ContDiff ℝ 5 w:=sw.of_le (by exact_mod_cast n5)
  have sm:frameEnergy b w 5≤E:=(smoothed_frameEnergy_le b 5 S con comm u f w fk wk rf rw'
    (fun q hq=>mf q (hq.trans n5)) (fun q hq=>mw q (hq.trans n5))).trans energy
  have lowf:=lower N n5 u h f cf rf hu energy
  have loww:=lower N n5 (S u) h' w sw.continuous rw' hS sm
  have grad(d:Fin 3):MemLp (fun x=>fderiv ℝ w x (b d)) 2 volX:=by
    simpa only [frameJet,iteratedFDeriv_one_apply] using mw 1 (by omega) (fun _:Fin 1=>d)
  have wf:ContDiff ℝ 1 w:=wk.of_le (by norm_num)
  have ff:ContDiff ℝ 1 f:=fk.of_le (by norm_num)
  have gr:⇑G=ᵐ[volX] physicalTransport b A g t w:=raw.trans ((packed_rate_is_classical _ _ p w wf rw' grad val derivs).2 t A g)
  have bg(x:X)(hx:x∉K):(∀d,A d (coefficientPhase t w x)=a₀ d) ∧ g (coefficientPhase t w x)=0:=
    off _ (fun z=>hx ⟨coefficientPhase t w x,z,rfl⟩)
  obtain ⟨fr,mr,rawb⟩:=rawEnergy 5 (by decide) t ht w (wk.of_le (by norm_num))
    (fun q hq=>mw q (by omega)) (fun x _ q hq=>loww x q (by omega)) bg
  have rawCap:frameEnergy b (physicalTransport b A g t w) 1≤H*(1+E):=rawb.trans (mul_le_mul_of_nonneg_left (add_le_add_right sm 1) h0)
  have rawErr:‖S G-G‖^2≤ε^2*c₀:=by
    rw [norm_sub_rev]
    calc
      _ ≤ ε^2*F*frameEnergy b (physicalTransport b A g t w) 1:=defect S ε ep approx G _ fr gr mr
      _ ≤ ε^2*F*(H*(1+E)):=mul_le_mul_of_nonneg_left rawCap (mul_nonneg (sq_nonneg _) f0)
      _ = _:=by dsimp only [c₀];ring
  obtain ⟨uerr,V,derr⟩:=jerr 5 (by decide) S ε ep con comm approx u f w (fk.of_le (by norm_num)) wf rf rw'
    (fun q hq=>mf q (by omega)) (fun q hq=>mw q (by omega))
  have ub:‖S u-u‖^2≤ε^2*J*E:=by rw [norm_sub_rev];exact uerr.trans (mul_le_mul_of_nonneg_left energy (mul_nonneg (sq_nonneg _) j0))
  let D:=fun j:Fin 3=>S (V j)-V j
  let v:=fun (j:Fin 3) x=>fderiv ℝ w x (b j)-fderiv ℝ f x (b j)
  have vr(j:Fin 3):⇑(D j)=ᵐ[volX] v j:=by
    filter_upwards [Lp.coeFn_sub (S (V j)) (V j),(derr j).1,(derr j).2.1] with x e q q'
    change (S (V j)-V j) x=_; rw [e,Pi.sub_apply,q,q']
  have vb(j:Fin 3):‖D j‖^2≤ε^2*J*E:=by
    dsimp only [D];rw [norm_sub_rev];exact (derr j).2.2.trans (mul_le_mul_of_nonneg_left energy (mul_nonneg (sq_nonneg _) j0))
  have vc(j:Fin 3):Continuous (v j):=((wf.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    ((ff.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  let a:=fun j:Fin 3=>A j ∘ coefficientPhase t w
  have ca(j:Fin 3):Continuous (a j):=(sa j).continuous.comp ((continuous_const.prodMk continuous_id).prodMk sw.continuous)
  obtain ⟨P,pr,pb⟩:=bounded_principal_fluxes a ca M m0 (fun j x=>cap j _) D v vc vr
  have pd:‖∑j,P j‖^2≤ε^2*c₁:=by
    have vv:(∑j,‖D j‖^2)≤3*(ε^2*J*E):=by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum (s:=univ) (fun j _=>vb j)
    calc
      _ ≤ _:=pb
      _ ≤ 3*M^2*(3*(ε^2*J*E)):=mul_le_mul_of_nonneg_left vv (by positivity)
      _ = _:=by dsimp only [c₁];ring
  have slope(j:Fin 3)(x:X):‖fderiv ℝ f x (b j)‖≤B:=by
    simpa only [frameJet,iteratedFDeriv_one_apply] using lowf x 1 (by decide) (fun _:Fin 1=>j)
  obtain ⟨R,rb,split⟩:=diff t (S u) u w f wf ff rw' rf slope
  have re:‖R‖^2≤ε^2*c₂:=by
    have rr:=pow_le_pow_left₀ (norm_nonneg _) rb 2
    rw [mul_pow] at rr
    exact rr.trans ((mul_le_mul_of_nonneg_left ub (sq_nonneg L)).trans_eq (by dsimp only [c₂];ring))
  let W:=G-((∑j,P j)+R)
  have repW:⇑W=ᵐ[volX] physicalTransport b A g t f:=by
    filter_upwards [Lp.coeFn_sub G ((∑j,P j)+R),Lp.coeFn_add (∑j,P j) R,
      Lp.coeFn_fun_finsetSum univ P,eventually_all.2 (fun j=>(pr j).1),gr,split] with x hg hr hs hp hG hx
    change (G-((∑j,P j)+R)) x=_
    rw [hg,Pi.sub_apply,hr,Pi.add_apply,hs,hG]
    simp_rw [hp]
    change physicalTransport b A g t w x-physicalTransport b A g t f x=(∑j,a j x (v j x))+R x at hx
    rw [←hx];abel
  refine ⟨W,repW,?_⟩
  have eq:S G-W=(S G-G)+(∑j,P j)+R:=by dsimp only [W];abel
  rw [eq]
  calc
    _ ≤ _:=three_norm_sq_bound _ _ _
    _ ≤ 3*(ε^2*c₀+ε^2*c₁+ε^2*c₂):=mul_le_mul_of_nonneg_left (add_le_add (add_le_add rawErr pd) re) (by norm_num)
    _ = _:=by ring
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
