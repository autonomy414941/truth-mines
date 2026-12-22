module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.FriedrichsTransport
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.TransportForcing
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SymmetricEnergy

/-! # Physical energies of the quasilinear Friedrichs family -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Jet" => EuclideanSpace ℝ (Option (Fin 3)×ι)
local notation "Piv" => Lp Val 2 volX
local notation "Pack" => Lp Jet 2 volX

/-- The packed L² jet agrees with the smoothed value and its classical first derivatives in the
actual transport rate. -/
theorem packed_rate_is_classical (e:Fin 3→X) (s:Piv) (p:Pack) (f:X→Val)
    (cf:ContDiff ℝ 1 f) (rep:⇑s=ᵐ[volX] f) (m:∀j,MemLp (fun x=>fderiv ℝ f x (e j)) 2 volX)
    (vals:∀i,coordinate (none,i) p=coordinate i s)
    (ders:∀j i,(coordDistr (some j,i) p)=∂_{e j} (coordDistr i s)) :
    (∀ᵐx ∂volX,jetSlot none (p x)=f x ∧ ∀j,jetSlot (some j) (p x)=fderiv ℝ f x (e j)) ∧
    ∀(t:ℝ) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val),
    (fun x=>spatialTransportRate A g ((t,x),p x))=ᵐ[volX]
      fun x=>(∑d:Fin 3,A d (coefficientPhase t f x) (fderiv ℝ f x (e d)))+g (coefficientPhase t f x) := by
  let pc:=fun i:ι=>Complex.ofRealCLM.comp (EuclideanSpace.proj i:Val→L[ℝ]ℝ)
  have cr(i:ι):⇑(coordL2 i s)=ᵐ[volX] pc i ∘ f:=
    (embed_coordinate_ae i s).trans (rep.fun_comp (pc i))
  have val(i:ι):(fun x=>p x (none,i))=ᵐ[volX] fun x=>f x i:=by
    have left: (coordinate (none,i) p:X→ℝ)=ᵐ[volX] fun x=>p x (none,i):=
      (EuclideanSpace.proj (none,i):Jet→L[ℝ]ℝ).coeFn_compLpL p
    have right: (coordinate i s:X→ℝ)=ᵐ[volX] fun x=>s x i:=
      (EuclideanSpace.proj i:Val→L[ℝ]ℝ).coeFn_compLpL s
    exact left.symm.trans ((vals i) ▸ right.trans (rep.fun_comp (fun v:Val=>v i)))
  have der(j:Fin 3)(i:ι):(fun x=>p x (some j,i))=ᵐ[volX] fun x=>fderiv ℝ f x (e j) i:=by
    let u: Piv:=(m j).toLp (fun x=>fderiv ℝ f x (e j))
    have ur:⇑u=ᵐ[volX] fun x=>fderiv ℝ f x (e j):=(m j).coeFn_toLp
    have dp(x:X):fderiv ℝ (pc i ∘ f) x (e j)=pc i (fderiv ℝ f x (e j)):=by
      rw [fderiv_comp x (pc i).differentiableAt ((cf.differentiable (by norm_num)).differentiableAt), (pc i).fderiv]
      rfl
    have ur':⇑(coordL2 i u)=ᵐ[volX] fun x=>fderiv ℝ (pc i ∘ f) x (e j):=
      ((embed_coordinate_ae i u).trans (ur.fun_comp (pc i))).trans (ae_of_all _ fun x=>(dp x).symm)
    have eq: (coordDistr (some j,i) p)=(coordDistr i u):=
      (ders j i).trans (physical_distribution_derivative _ (((pc i).contDiff.comp cf).differentiable (by norm_num)) _ _ _ (cr i) ur')
    have E:coordL2 (some j,i) p=coordL2 i u:=
      phys_injective eq
    have h:= (embed_coordinate_ae (some j,i) p).symm.trans (E ▸ ur')
    filter_upwards [h] with x hx
    rw [dp] at hx
    exact congrArg Complex.re hx
  have all:∀ᵐx ∂volX,jetSlot none (p x)=f x ∧ ∀j,jetSlot (some j) (p x)=fderiv ℝ f x (e j):=by
    filter_upwards [eventually_all.2 val,eventually_all.2 (fun j=>eventually_all.2 (der j))] with x h0 h1
    exact ⟨by ext i;exact h0 i,fun j=>by ext i;exact h1 j i⟩
  refine ⟨all,fun t A g=>?_⟩
  filter_upwards [all] with x h
  simp only [spatialTransportRate,coefficientPhase,h.1,h.2]

/-- In ℝ³ two spare orders bound a pointwise physical jet by the total vector jet energy
independently of the smoothing order. -/
theorem lower_jets_by_true_energy (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ):
    ∃L:ℝ,0≤L ∧ ∀N:ℕ,k≤N→∀(u:Piv) (h:ι→Native (N+2))
      (g:X→Val),Continuous g→⇑u=ᵐ[volX] g→(IsNativeLift h u)→
      ∀α:FrameIndex 3 k,α.1.val+2≤k→∀x,‖frameJet b g x α.2‖^2≤
        L*frameEnergy b g k := by
  classical
  obtain ⟨D,_,⟨C,_,c0,_,bounds⟩,M,_,graph⟩:=native_vector_energy_graph (ι:=ι) b k
  let n:ℝ:=Fintype.card (FrameIndex 3 k)
  let m:=∑β:FrameIndex 3 k,(M β)^2
  have m0:0≤m:=sum_nonneg fun _ _=>sq_nonneg _
  have n0:0≤n:=Nat.cast_nonneg _
  refine ⟨m*(C^2*n),mul_nonneg m0 (mul_nonneg (sq_nonneg _) n0),fun N kn u h g cg rep hi α low x=>?_⟩
  obtain ⟨A,act⟩:=lower_native_physical (N+2) k (by omega)
  let z:=fun i:ι=>A (h i)
  have down(i:ι):(z i).toDistr=(h i).toDistr:=by
    rw [←physical_toDistr k (z i),←physical_toDistr (N+2) (h i),act]
  obtain ⟨f,sf,r,jet⟩:=graph N kn u h z hi down
  have fg:f=g:=(sf.continuous.ae_eq_iff_eq volX cg).mp (r.symm.trans rep)
  subst g
  let Q:=fun (i:ι) (β:FrameIndex 3 k)=>‖D β (z i)‖^2
  have each(i:ι):‖z i‖^2≤C^2*n*(∑β,Q i β):=by
    have h:‖z i‖≤C*∑β,‖D β (z i)‖:=(bounds (z i)).1
    have q:(∑β,‖D β (z i)‖)^2≤n*(∑β,Q i β):=by
      simpa only [n,Q,card_univ] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun β:FrameIndex 3 k=>‖D β (z i)‖))
    have e:=pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at e
    exact e.trans ((mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have summed:(∑i,‖z i‖^2)≤C^2*n*(∑β:FrameIndex 3 k,∑i:ι,Q i β):=by
    have s:=sum_le_sum (s:=(univ:Finset ι)) (fun i _=>each i)
    rw [←mul_sum,sum_comm] at s
    exact s
  have eqE(β:FrameIndex 3 k):(∫y,‖frameJet b f y β.2‖^2 ∂volX)=∑i:ι,Q i β:=(jet β).2.2.1
  have mm:(M α)^2≤m:=single_le_sum (s:=univ) (f:=fun β:FrameIndex 3 k=>(M β)^2) (fun _ _=>sq_nonneg _) (mem_univ α)
  unfold frameEnergy
  simp_rw [eqE]
  exact ((jet α).2.2.2 low x).trans ((mul_le_mul mm summed (sum_nonneg fun _ _=>sq_nonneg _) m0).trans_eq (mul_assoc _ _ _).symm)

/-- A coefficient constant outside a compact core has bounded multiplier and divergence,
controlled by the lower state jets. -/
theorem principal_coefficient_work_bounds {K:Set X} (ck:IsCompact K)
    (b:OrthonormalBasis (Fin 3) ℝ X) (T D B:ℝ) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(f:X→Val) (g:((ℝ×X)×Val)→Val→L[ℝ]Val)
      (a₀:Val→L[ℝ]Val),ContDiff ℝ 1 f→ContDiff ℝ 1 g→
      PhaseSymbolBound K t f g 1 D→
      FrameBoundOn K b f 1 B→
      (∀x∉K,g (coefficientPhase t f x)=a₀)→
      let A:=g ∘ coefficientPhase t f
      Differentiable ℝ A ∧ (∀x,‖A x‖≤max C ‖a₀‖) ∧ MemLp A ⊤ volX ∧
      ∀d:Fin 3,(∀x,‖fderiv ℝ A x (b d)‖≤C) ∧ MemLp (fun x=>fderiv ℝ A x (b d)) ⊤ volX := by
  obtain ⟨C,c0,bnd⟩:=coefficient_phase_low (V:=Val) (W:=Val→L[ℝ]Val) ck b 1 T D B
  refine ⟨C,c0,fun t ht f g a₀ sf sg outer low off=>?_⟩
  let A:=g ∘ coefficientPhase t f
  have sA:ContDiff ℝ 1 A:=sg.comp ((contDiff_const.prodMk contDiff_id).prodMk sf)
  have bound:=bnd t ht f g sf sg outer low
  have bg(x:X):‖A x‖≤max C ‖a₀‖:=by
    by_cases hx:x∈K
    · have h:‖A x‖≤C:=by simpa only [norm_iteratedFDeriv_zero] using bound 0 (by omega) x hx
      exact h.trans (le_max_left _ _)
    · change ‖g (coefficientPhase t f x)‖≤_
      rw [off x hx]; exact le_max_right _ _
  refine ⟨sA.differentiable (by norm_num),bg,memLp_top_of_bound sA.continuous.aestronglyMeasurable _ (.of_forall bg),fun d=>?_⟩
  have db(x:X):‖fderiv ℝ A x (b d)‖≤C:=by
    by_cases hx:x∈K
    · have h:‖fderiv ℝ A x‖≤C:=by simpa only [norm_iteratedFDeriv_one] using bound 1 (by omega) x hx
      exact ((fderiv ℝ A x).le_opNorm (b d)).trans (by simpa using h)
    · have loc:A=ᶠ[nhds x] fun _:X=>a₀:=by
        filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact off y hy
      rw [loc.fderiv_eq, (hasFDerivAt_const a₀ x).fderiv];simpa using c0
  have dc:Continuous (fun x=>fderiv ℝ A x (b d)):=(sA.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact ⟨db,memLp_top_of_bound dc.aestronglyMeasurable _ (.of_forall db)⟩

/-- Bound the finitely many coefficient derivatives on the actual compact spacetime-state box. -/
theorem compact_coefficient_derivatives {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K:Set X} (ck:IsCompact K) (T B:ℝ) (k:ℕ)
    (A:((ℝ×X)×Val)→W) (sa:ContDiff ℝ k A):
    ∃D:ℝ,0≤D ∧ ∀t:ℝ,|t|≤T→∀x∈K,∀z:Val,‖z‖≤B→∀j≤k,‖iteratedFDeriv ℝ j A ((t,x),z)‖≤D := by
  classical
  let Q: Set ((ℝ×X)×Val):=(Icc (-T) T ×ˢ K) ×ˢ Metric.closedBall 0 B
  have cq:IsCompact Q:=(isCompact_Icc.prod ck).prod (isCompact_closedBall (0:Val) B)
  have cont (i:Fin (k+1)):Continuous (fun y=>‖iteratedFDeriv ℝ i.val A y‖):=
    (sa.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).norm
  choose D cap using (fun i:Fin (k+1)=>cq.bddAbove_image (cont i).continuousOn)
  let C:=∑i:Fin (k+1),|D i|
  refine ⟨C,sum_nonneg (fun _ _=>abs_nonneg _),fun t ht x hx z hz j hj=>?_⟩
  let q:Fin (k+1):=⟨j,Nat.lt_succ_of_le hj⟩
  have inside:((t,x),z)∈Q:=⟨⟨abs_le.mp ht,hx⟩,by simpa using hz⟩
  have v:‖iteratedFDeriv ℝ j A ((t,x),z)‖≤D q:=cap q ⟨((t,x),z),inside,rfl⟩
  exact v.trans ((le_abs_self _).trans (single_le_sum (s:=univ) (f:=fun i=>|D i|)
    (fun _ _=>abs_nonneg _) (mem_univ q)))

/-- The time derivative of a physical Friedrichs jet is the same smoothing operator applied to the
corresponding raw forcing jet. -/
theorem regularized_curve_jet_evolution (b:OrthonormalBasis (Fin 3) ℝ X) (k N:ℕ) (kn:k≤N)
    (S:Piv→L[ℝ]Piv)
    (comm:CommutesWeak S):
    ∃J:FrameIndex 3 k→(ι→Native (N+2))→L[ℝ]Piv,
      (∀(v:ι→Native (N+2)) (u:Piv),(IsNativeLift v u)→
        ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧ ∀α:FrameIndex 3 k,⇑(J α v)=ᵐ[volX] fun x=>frameJet b f x α.2) ∧
      ∀(H:ℝ→ι→Native (N+2)) (dH:ι→Native (N+2)) (t:ℝ)
        (u G:Piv) (rhs:X→Val),(∀i,HasDerivAt (fun s=>H s i) (dH i) t)→
      (IsNativeLift (H t) u)→
      (IsNativeLift dH (S G))→ContDiff ℝ k rhs→⇑G=ᵐ[volX] rhs→
      (SquareIntegrableJets b rhs k)→
      ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧ ∀α:FrameIndex 3 k,
        ⇑(J α (H t))=ᵐ[volX] (fun x=>frameJet b f x α.2) ∧
        ∃z:Piv,⇑z=ᵐ[volX] (fun x=>frameJet b rhs x α.2) ∧
          HasDerivAt (fun s=>J α (H s)) (S z) t := by
  obtain ⟨J,act⟩:=physical_jet_operators (ι:=ι) b k N kn
  refine ⟨J,fun v u hv=>?_,fun H dH t u G rhs dh hu hg sr gr jets=>?_⟩
  · obtain ⟨f,cf,fr,der⟩:=act v u hv
    exact ⟨f,cf,fr,fun α=>(der α).1⟩
  · obtain ⟨f,cf,fr,der⟩:=act (H t) u hu
    obtain ⟨_,_,_,d⟩:=act dH (S G) hg
    obtain ⟨Z,zr,sc⟩:=regularizer_commutes_classical_system b k S comm G rhs sr gr jets
    refine ⟨f,cf,fr,fun α=>?_⟩
    have hk:α.1.val≤k:=Nat.le_of_lt_succ α.1.isLt
    let p:=Z α.1.val hk α.2
    have eq:J α dH=S p:=eq_of_coordinate_distributions _ _ (fun i=>((d α).2 i).trans (sc _ hk α.2 i))
    exact ⟨(der α).1,p,zr _ hk α.2,eq ▸ (J α).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 dh)⟩
/-- Each physical frame word is an H¹ test field, with gradient given by its next-order words. -/
theorem physical_frame_H1 (b:Fin 3→X) (k:ℕ) (f:X→Val) (sf:ContDiff ℝ (k+1:ℕ) f)
    (jets:SquareIntegrableJets b f (k+1))
    (α:FrameIndex 3 k) :
    let w:=fun x=>frameJet b f x α.2
    ContDiff ℝ 1 w ∧ MemLp w 2 volX ∧ ∀d:Fin 3,MemLp (fun x=>fderiv ℝ w x (b d)) 2 volX := by
  have qk:α.1.val≤k:=Nat.le_of_lt_succ α.1.isLt
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin α.1.val=>X) Val (fun i=>b (α.2 i))
  have cd:ContDiff ℝ 1 (iteratedFDeriv ℝ α.1.val f):=sf.iteratedFDeriv_right (by norm_cast;omega)
  have sq:ContDiff ℝ (α.1.val+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.succ_le_succ qk)
  refine ⟨ev.contDiff.comp cd,jets _ (by omega) α.2,fun d=>?_⟩
  have eq:(fun x=>fderiv ℝ (fun y=>frameJet b f y α.2) x (b d))=
      (fun x=>frameJet b f x (Fin.snoc α.2 d)):=funext (fun x=>
    (directional_frame_commutes b (b d) _ f sq α.2 x).trans (differentiated_frameJet b d _ f sq x α.2))
  rw [eq];exact jets _ (by omega) _

/-- The full differentiated Hᵏ energy has a two-sided tame rate that is uniform in the smoothing. -/
theorem friedrichs_total_energy_rate {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (one:1 ≤ l) (lk:l≤k) (sp:k≤2*l) (T D B:ℝ) (d0:0≤D) (b0:0≤B):
    ∃C:ℝ,0≤C ∧ ∀(S:Piv→L[ℝ]Piv),(∀z,‖S z‖≤‖z‖)→(∀z y,⟪S z,y⟫_ℝ=⟪z,S y⟫_ℝ)→
      ∀t:ℝ,|t|≤T→∀(f:X→Val) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val)
      (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val),
      ContDiff ℝ (k+1:ℕ) f→(∀d,ContDiff ℝ k (A d))→ContDiff ℝ k g→
      (∀d p,(A d p).toLinearMap.IsSymmetric)→
      (∀x∈K,∀j≤k,(∀d,‖iteratedFDeriv ℝ j (A d) (coefficientPhase t f x)‖≤D) ∧
        ‖iteratedFDeriv ℝ j g (coefficientPhase t f x)‖≤D)→
      FrameBoundOn K b f l B→
      (∀x∉K,(∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0)→
      (SquareIntegrableJets b f (k+1))→
      ∀U:FrameIndex 3 k→ℝ→Piv,(∀α,⇑(S (U α t))=ᵐ[volX] fun x=>frameJet b f x α.2)→
      (∀α:FrameIndex 3 k,(∫x in K,‖frameJet b f x α.2‖^2 ∂volX)≤∑β,‖U β t‖^2)→
      let rhs:=fun x=>(∑d:Fin 3,A d (coefficientPhase t f x) (fderiv ℝ f x (b d)))+g (coefficientPhase t f x)
      (∀α,∃z:Piv,⇑z=ᵐ[volX] (fun x=>frameJet b rhs x α.2) ∧ HasDerivAt (U α) (S z) t)→
      ∃r:ℝ,HasDerivAt (fun s=>∑α,‖U α s‖^2) r t ∧ |r|≤C*(1+∑α,‖U α t‖^2) := by
  classical
  obtain ⟨P,p0,work⟩:=principal_coefficient_work_bounds (ι:=ι) ck b T D B
  have qk(α:FrameIndex 3 k):α.1.val≤k:=Nat.le_of_lt_succ α.1.isLt
  have split(α:FrameIndex 3 k):α.1.val≤2*(min α.1.val l):=by have:=qk α; omega
  choose H h0 bound using (fun α:FrameIndex 3 k=>transport_source_decomposition (V:=Val) (Y:=Val) ck b α.1.val
    (min α.1.val l) (min_le_left _ _) (split α) T D B d0 b0)
  let P':=3*P+1
  have ppos:0≤P':=by dsimp [P'];positivity
  let C:=P'+∑α,H α
  refine ⟨C,add_nonneg ppos (sum_nonneg (fun i _=>h0 i)),fun S con sym t ht f A g a₀ sf sA sg sA' outer low off jf U sm high raw=>?_⟩
  let E:=∑α,‖U α t‖^2
  have e0:0≤E:=sum_nonneg fun _ _=>sq_nonneg _
  let J:=fun (d:Fin 3)=>A d ∘ coefficientPhase t f
  let rhs:=fun x=>(∑d:Fin 3,J d x (fderiv ℝ f x (b d)))+g (coefficientPhase t f x)
  have oneK:1 ≤ k:=one.trans lk
  have wa(d:Fin 3):=work t ht f (A d) (a₀ d) (sf.of_le (by norm_cast;omega))
    ((sA d).of_le (by exact_mod_cast oneK)) (fun x hx j hj=>(outer x hx j (hj.trans oneK)).1 d)
    (fun x hx j hj=>low x hx j (hj.trans one)) (fun x hx=>(off x hx).1 d)
  have each(α:FrameIndex 3 k):∃r:ℝ,HasDerivAt (fun s=>‖U α s‖^2) r t ∧
      |r|≤P'*‖U α t‖^2+H α*(1+E):=by
    let w:=fun x=>frameJet b f x α.2
    let dw:=fun (d:Fin 3) x=>fderiv ℝ w x (b d)
    obtain ⟨wc,wm,dwm⟩:=physical_frame_H1 b k f sf jf α
    obtain ⟨R,rr,rbd⟩:=bound α t ht f A g (sf.of_le (by exact_mod_cast Nat.succ_le_succ (qk α)))
      (fun d=>(sA d).of_le (by exact_mod_cast qk α)) (sg.of_le (by exact_mod_cast qk α))
      (fun x hx j hj=>outer x hx j (hj.trans (qk α))) (fun x hx j hj=>low x hx j (hj.trans (min_le_right _ _)))
      E e0 (fun j hj a=>high ⟨⟨j,Nat.lt_succ_of_le (hj.trans (qk α))⟩,a⟩) a₀ off α.2
    have pm(d:Fin 3):MemLp (fun x=>J d x (dw d x)) 2 volX:=by
      have dc:Continuous (dw d):=(wc.continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact (dwm d).of_le_mul (c:=max P ‖a₀ d‖) (((wa d).1.continuous.clm_apply dc).aestronglyMeasurable)
        (.of_forall fun x=>((J d x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((wa d).2.1 x) (norm_nonneg _)))
    let G:=fun d:Fin 3=>(pm d).toLp (fun x=>J d x (dw d x))
    have gr(d:Fin 3):⇑(G d)=ᵐ[volX] fun x=>J d x (dw d x):=(pm d).coeFn_toLp
    obtain ⟨z,zr,de⟩:=raw α
    have eq:z=(∑d,G d)+R:=by
      apply Lp.ext
      filter_upwards [zr,rr,Lp.coeFn_add (∑d,G d) R,Lp.coeFn_fun_finsetSum univ G,eventually_all.2 gr] with x hz hr hp hs hg
      rw [hz,hp,Pi.add_apply,hs,hr];simp_rw [hg];abel
    have du:HasDerivAt (U α) ((∑d,S (G d))+S R) t:=by simpa only [eq,map_add,map_sum] using de
    obtain ⟨r,dr,rb⟩:=friedrichs_energy_rate (fun j:Fin 3=>b j) S sym con J (fun d x=>sA' d _) (fun d=>(wa d).1)
      (fun d=>(wa d).2.2.1) (fun d=>((wa d).2.2.2 d).2) (fun _=>P) (fun _=>p0)
      (fun d=>.of_forall ((wa d).2.2.2 d).1) (U α) t w (sm α) (wc.differentiable (by norm_num)) wm dwm G gr (S R) du
    have nr:‖S R‖^2≤H α*(1+E):=(pow_le_pow_left₀ (norm_nonneg _) (con R) 2).trans rbd
    refine ⟨r,dr,rb.trans ?_⟩
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,P'] using
      add_le_add_right nr (((∑_:Fin 3,P)+1)*‖U α t‖^2)
  choose r dr rb using each
  refine ⟨∑α,r α,?_,?_⟩
  · exact HasDerivAt.fun_sum (fun i _=>dr i)
  · calc
      |∑α,r α| ≤ ∑α,|r α|:=abs_sum_le_sum_abs _ _
      _ ≤ ∑α,(P'*‖U α t‖^2+H α*(1+E)):=sum_le_sum fun i _=>rb i
      _ = P'*E+(∑α,H α)*(1+E):=by rw [sum_add_distrib,←mul_sum,←sum_mul]
      _ ≤ C*(1+E):=by dsimp only [C];nlinarith
/-- A continuous representative of a native Hᴺ⁺² lift has all frame words up to N in L². -/
theorem physical_graph_of_high_lift (b:OrthonormalBasis (Fin 3) ℝ X) (N:ℕ)
    (u:Piv) (h:ι→Native (N+2)) (f:X→Val) (cf:Continuous f) (rep:⇑u=ᵐ[volX] f)
    (hi:IsNativeLift h u):
    ContDiff ℝ N f ∧ SquareIntegrableJets b f N := by
  obtain ⟨J,act⟩:=physical_jet_operators (ι:=ι) b N N le_rfl
  obtain ⟨g,sg,rg,js⟩:=act h u hi
  have eq:g=f:=(sg.continuous.ae_eq_iff_eq volX cf).mp (rg.symm.trans rep)
  subst f
  refine ⟨sg,fun q hq a=>?_⟩
  let α:FrameIndex 3 N:=⟨⟨q,Nat.lt_succ_of_le hq⟩,a⟩
  exact (memLp_congr_ae (js α).1).mp (Lp.memLp _)

/-- Unsmoothed physical energy controls the state, the local energies of the smoothed state, and
its pointwise lower jets. -/
theorem smoothing_energy_controls (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ):
    ∃L:ℝ,0≤L ∧ ∀N:ℕ,k≤N→∀(S:Piv→L[ℝ]Piv),(∀z,‖S z‖≤‖z‖)→
    (CommutesWeak S)→
    ∀(u:Piv) (h h':ι→Native (N+2)) (f g:X→Val),Continuous f→Continuous g→
      ⇑u=ᵐ[volX] f→⇑(S u)=ᵐ[volX] g→
      (IsNativeLift h u)→(IsNativeLift h' (S u))→
      ∀Z:FrameIndex 3 k→Piv,(∀α,⇑(Z α)=ᵐ[volX] fun x=>frameJet b f x α.2)→
      let E:=∑α,‖Z α‖^2
      ‖u‖^2≤E ∧ (∀α:FrameIndex 3 k,⇑(S (Z α))=ᵐ[volX] (fun x=>frameJet b g x α.2) ∧
        ∀K:Set X,(∫x in K,‖frameJet b g x α.2‖^2 ∂volX)≤E) ∧
      ∀α:FrameIndex 3 k,α.1.val+2≤k→∀x,‖frameJet b g x α.2‖^2≤L*E := by
  classical
  obtain ⟨L,l0,low⟩:=lower_jets_by_true_energy (ι:=ι) b k
  refine ⟨L,l0,fun N kn S con comm u h h' f g cf cg rep repg lift liftg Z rZ=>?_⟩
  obtain ⟨sf,mf⟩:=physical_graph_of_high_lift b N u h f cf rep lift
  obtain ⟨sg,mg⟩:=physical_graph_of_high_lift b N (S u) h' g cg repg liftg
  have c:=regularized_ordered_jets_contract b k S con comm u f g (sf.of_le (by exact_mod_cast kn))
    (sg.of_le (by exact_mod_cast kn)) rep repg (fun q hq=>mf q (hq.trans kn)) (fun q hq=>mg q (hq.trans kn))
  have single(α:FrameIndex 3 k):‖Z α‖^2≤∑β,‖Z β‖^2:=single_le_sum (s:=univ) (f:=fun β=>‖Z β‖^2)
    (fun _ _=>sq_nonneg _) (mem_univ α)
  let z:FrameIndex 3 k:=⟨0,Fin.elim0⟩
  have zu:Z z=u:=by
    apply Lp.ext
    filter_upwards [rZ z,rep] with x hj hx
    rw [hj,hx]
    change frameJet b f x (Fin.elim0:Fin 0→Fin 3)=f x
    simp [frameJet,iteratedFDeriv_zero_apply]
  have each(α:FrameIndex 3 k):=c α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2 (Z α) (rZ α)
  refine ⟨by rw [←zu];exact single z,fun α=>⟨(each α).1,fun K=>?_⟩,fun α ha x=>?_⟩
  · have m:=mg α.1.val ((Nat.le_of_lt_succ α.1.isLt).trans kn) α.2
    exact (setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m) (ae_of_all _ fun y=>sq_nonneg _)).trans ((each α).2.trans (single α))
  · exact (low N kn (S u) h' g cg repg liftg α ha x).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun β _=>(each β).2)) l0)

/-- A simultaneous Cᵏ cap for the principal matrices and source on the localized state box. -/
theorem system_coefficient_cap {K:Set X} (ck:IsCompact K) (T B:ℝ) (k:ℕ)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (sa:∀d,ContDiff ℝ k (A d)) (sg:ContDiff ℝ k g):
    ∃D:ℝ,0≤D ∧ ∀t:ℝ,|t|≤T→∀(f:X→Val),(∀x∈K,‖f x‖≤B)→∀x∈K,∀j≤k,
      (∀d,‖iteratedFDeriv ℝ j (A d) (coefficientPhase t f x)‖≤D) ∧
      ‖iteratedFDeriv ℝ j g (coefficientPhase t f x)‖≤D := by
  classical
  choose H h0 cap using (fun d=>compact_coefficient_derivatives ck T B k (A d) (sa d))
  obtain ⟨P,p0,p⟩:=compact_coefficient_derivatives ck T B k g sg
  have hn:0≤∑d,H d:=sum_nonneg (fun i _=>h0 i)
  refine ⟨P+∑d,H d,add_nonneg p0 hn,fun t ht f hf x hx j hj=>⟨fun d=>?_,?_⟩⟩
  · exact (cap d t ht x hx (f x) (hf x hx) j hj).trans ((single_le_sum (s:=univ) (f:=H)
      (fun i _=>h0 i) (mem_univ d)).trans (le_add_of_nonneg_left p0))
  · exact (p t ht x hx (f x) (hf x hx) j hj).trans (le_add_of_nonneg_right hn)

/-- The first-exit interval is chosen before the initial datum and the smoothing parameters. -/
theorem uniform_scalar_lifespan (T D C:ℝ) (ht:0<T) (c0:0≤C):
    ∃δ:ℝ,0<δ ∧ δ<T ∧ ∀F:ℝ→ℝ,(∀t,|t|<T→DifferentiableAt ℝ F t)→F 0≤D→
      (∀t,|t|<T→F t≤D+1→|deriv F t|≤C)→∀t,|t|≤δ→F t≤D+3/4 := by
  let A:Type:={F:ℝ→ℝ // (∀t,|t|<T→DifferentiableAt ℝ F t) ∧ F 0≤D ∧
      ∀t,|t|<T→F t≤D+1→|deriv F t|≤C}
  obtain ⟨δ,dp,lt,q⟩:=common_energy_lifespan (ι:=A) T D C ht c0 (fun i=>i.val) (fun i=>deriv i.val)
    (fun i t h=>(i.property.1 t h).hasDerivAt) (fun i=>i.property.2.1) (fun i=>i.property.2.2)
  exact ⟨δ,dp,lt,fun F df f0 rate=>q ⟨F,df,f0,rate⟩⟩
set_option maxHeartbeats 800000 in
/-- Jet operators for the packed nonlinear ODE, with the full energy rate wherever the cutoff is
inactive and the lower jets stay bounded. -/
theorem physical_friedrichs_energy_operators {K:Set X} (ck:IsCompact K)
    (b:OrthonormalBasis (Fin 3) ℝ X) (k l:ℕ) (ol:1 ≤ l) (lk:l≤k) (sp:k≤2*l)
    (T B:ℝ) (b0:0≤B) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (sA:∀d,ContDiff ℝ k (A d)) (sg:ContDiff ℝ k g)
    (symA:∀d p,(A d p).toLinearMap.IsSymmetric):
    ∃C:ℝ,0≤C ∧ ∀N:ℕ,k+1≤N→∀(S:Piv→L[ℝ]Piv),(∀z,‖S z‖≤‖z‖)→(∀z y,⟪S z,y⟫_ℝ=⟪z,S y⟫_ℝ)→
    (CommutesWeak S)→
    ∃J:FrameIndex 3 k→(ι→Native (N+2))→L[ℝ]Piv,
      (∀(v:ι→Native (N+2)) (u:Piv),(IsNativeLift v u)→
        ∃f:X→Val,ContDiff ℝ N f ∧ ⇑u=ᵐ[volX] f ∧ ∀α:FrameIndex 3 k,⇑(J α v)=ᵐ[volX] fun x=>frameJet b f x α.2) ∧
      ∀t:ℝ,|t|≤T→∀(H:ℝ→ι→Native (N+2)) (dH v:ι→Native (N+2))
      (u G:Piv) (p:Lp (EuclideanSpace ℝ (Option (Fin 3)×ι)) 2 volX) (f:X→Val),
      (∀i,HasDerivAt (fun s=>H s i) (dH i) t)→(IsNativeLift (H t) u)→
      (IsNativeLift dH (S G))→
      (IsNativeLift v (S u))→Continuous f→⇑(S u)=ᵐ[volX] f→
      (∀i,coordinate (none,i) p=coordinate i (S u))→
      (∀d i,(coordDistr (some d,i) p)=∂_{b d} (coordDistr i (S u)))→
      (⇑G=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),p x))→
      FrameBoundOn K b f l B→
      (∀x∉K,(∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0)→
      ∃r:ℝ,HasDerivAt (fun s=>∑α,‖J α (H s)‖^2) r t ∧ |r|≤C*(1+∑α,‖J α (H t)‖^2) := by
  classical
  obtain ⟨D,d0,bounded⟩:=system_coefficient_cap ck T B k A g sA sg
  obtain ⟨C,c0,rate⟩:=friedrichs_total_energy_rate (ι:=ι) ck b k l ol lk sp T D B d0 b0
  obtain ⟨L,l0,control⟩:=smoothing_energy_controls (ι:=ι) b k
  refine ⟨C,c0,fun N kn S con sym comm=>?_⟩
  have kn':k≤N:=by omega
  obtain ⟨J,st,evo⟩:=regularized_curve_jet_evolution b k N kn' S comm
  refine ⟨J,st,fun t ht H dH v u G p f dh lift dr native cf rep vals ders raw low off=>?_⟩
  obtain ⟨sf,mf⟩:=physical_graph_of_high_lift b N (S u) v f cf rep native
  have sk:ContDiff ℝ (k+1:ℕ) f:=sf.of_le (by exact_mod_cast kn)
  have sk':ContDiff ℝ k f:=sf.of_le (by exact_mod_cast kn')
  have first:ContDiff ℝ 1 f:=sf.of_le (by norm_cast;omega)
  have grad(d:Fin 3):MemLp (fun x=>fderiv ℝ f x (b d)) 2 volX:=by
    simpa only [frameJet,iteratedFDeriv_one_apply] using mf 1 (by omega) (fun _:Fin 1=>d)
  let a:=fun d:Fin 3=>A d ∘ coefficientPhase t f
  let B':=g ∘ coefficientPhase t f
  let d:=fun (j:Fin 3) (x:X)=>fderiv ℝ f x (b j)
  let rhs:=fun x=>(∑j:Fin 3,a j x (d j x))+B' x
  have phase:ContDiff ℝ k (coefficientPhase t f):=(contDiff_const.prodMk contDiff_id).prodMk sk'
  have ca(j:Fin 3):ContDiff ℝ k (a j):=(sA j).comp phase
  have cb:ContDiff ℝ k B':=sg.comp phase
  have cd(j:Fin 3):ContDiff ℝ k (d j):=((contDiff_succ_iff_fderiv.mp sk).2.2).clm_apply contDiff_const
  have cr:ContDiff ℝ k rhs:=(ContDiff.sum (fun j _=>(ca j).clm_apply (cd j))).add cb
  have gr:⇑G=ᵐ[volX] rhs:=raw.trans ((packed_rate_is_classical (fun j=>b j) (S u) p f first rep grad vals ders).2 t A g)
  have mR:=spatial_transport_jet_memLp ck (fun j=>b j) k f a B' a₀ sk ca cb off (fun q hq=>mf q (hq.trans kn))
  obtain ⟨f',cf',rep',w⟩:=evo H dH t u G rhs dh lift dr cr gr mR
  let U:=fun (α:FrameIndex 3 k) s=>J α (H s)
  have z:=control N kn' S con comm u (H t) v f' f cf'.continuous cf rep' rep lift native
    (fun α=>U α t) (fun α=>(w α).1)
  have fb(x:X)(hx:x∈K):‖f x‖≤B:=by
    simpa only [frameJet,iteratedFDeriv_zero_apply] using low x hx 0 (Nat.zero_le _) (Fin.elim0:Fin 0→Fin 3)
  exact rate S con sym t ht f A g a₀ sk sA sg symA (bounded t ht f fb) low off
    (fun q hq=>mf q (hq.trans kn)) U (fun α=>(z.2.1 α).1) (fun α=>(z.2.1 α).2 K) (fun α=>(w α).2)
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
