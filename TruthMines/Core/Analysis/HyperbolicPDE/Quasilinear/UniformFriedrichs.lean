module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.TransportEnergy

/-! # A common H⁵ lifespan for the genuine nonlinear Friedrichs family -/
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
/-- Total physical jet energy is the sum of the squared L² jet norms and includes the state norm. -/
theorem physical_total_energy_eq (b:Fin 3→X) (k:ℕ) (u:Piv) (f:X→Val)
    (rep:⇑u=ᵐ[volX] f) (Z:FrameIndex 3 k→Piv) (rZ:∀α,⇑(Z α)=ᵐ[volX] fun x=>frameJet b f x α.2):
    ‖u‖^2≤∑α,‖Z α‖^2 ∧ (∑α,‖Z α‖^2)=(frameEnergy b f k) := by
  classical
  let z:FrameIndex 3 k:=⟨0,Fin.elim0⟩
  have eq:Z z=u:=by
    apply Lp.ext
    filter_upwards [rZ z,rep] with x he hu
    rw [he,hu]
    change frameJet b f x (Fin.elim0:Fin 0→Fin 3)=f x
    simp [frameJet,iteratedFDeriv_zero_apply]
  refine ⟨?_,sum_congr rfl (fun α _=>?_)⟩
  · rw [←eq]
    exact single_le_sum (s:=univ) (f:=fun α=>‖Z α‖^2) (fun _ _=>sq_nonneg _) (mem_univ z)
  · exact sq_norm_of_rep _ (rZ α)

set_option maxHeartbeats 900000 in
/-- One H⁵ interval for all smoothing orders ≥6 and all data in the same ball. On this interval
the cutoff is inactive. -/
theorem friedrichs_base_interval {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (T D:ℝ) (ht:0<T) (d0:0≤D)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
    (sA:∀d,ContDiff ℝ 5 (A d)) (sg:ContDiff ℝ 5 g) (symA:∀d p,(A d p).toLinearMap.IsSymmetric)
    (off:∀t:ℝ,∀f:X→Val,∀x∉K,(∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0):
    ∃R:ℝ≥0,∃δ:ℝ,0<δ ∧ δ<T ∧ ∀N:ℕ,6≤N→∀{ε:ℝ},∀frame:FriedrichsFrame (ι:=ι) b (N+2) ε,
      ∀(U G:ℝ→Piv) (H:ℝ→ι→Native (N+2)) (f₀:X→Val),Continuous f₀→⇑(U 0)=ᵐ[volX] f₀→
      (frameEnergy b f₀ 5)≤D→
      (∀t,|t|<T→∀i,physical (N+2) (H t i)=coordL2 i (U t) ∧
        HasDerivAt (fun s=>H s i) (frame.gain (coordinate i (G t))) t)→
      (∀t,|t|<T→‖U t‖≤R→⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),frame.jet (U t) x))→
      ∀t,|t|≤δ→‖U t‖≤R ∧ (⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),frame.jet (U t) x)) ∧
        ∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
          (frameEnergy b f 5)≤D+3/4 := by
  classical
  obtain ⟨L,l0,control⟩:=smoothing_energy_controls (ι:=ι) b 5
  let B:=1+L*(D+1)
  have bp:0≤B:=by dsimp [B];positivity
  let R:ℝ≥0:=⟨D+2,by linarith⟩
  obtain ⟨C,c0,operators⟩:=physical_friedrichs_energy_operators ck b 5 3 (by decide) (by decide) (by decide)
    T B bp A g a₀ sA sg symA
  obtain ⟨δ,dp,dt,bar⟩:=uniform_scalar_lifespan T D (C*(1+(D+1))) ht (by positivity)
  refine ⟨R,δ,dp,dt,fun N n6 ε frame U G H f₀ cf₀ rf₀ data hjets raw=>?_⟩
  rcases frame with ⟨S,P,gain,cs,represents,vals,ders,_,comm⟩
  have con:=fun z=>(cs z).1
  have sym:=fun z=>(cs z).2
  obtain ⟨J,st,rate⟩:=operators N n6 S con sym comm
  let Y:=fun t:ℝ=>∑α:FrameIndex 3 5,‖J α (H t)‖^2
  have n5:5≤N:=by omega
  have scalarNorm(y:ℝ)(hy:y^2≤D+1):y≤(R:ℝ):=by change y≤D+2; nlinarith [sq_nonneg (y-1)]
  have physical(t:ℝ)(tr:|t|<T):∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
      (∀α:FrameIndex 3 5,⇑(J α (H t))=ᵐ[volX] fun x=>frameJet b f x α.2) ∧
      ‖U t‖^2≤Y t ∧ Y t=(frameEnergy b f 5):=by
    obtain ⟨f,cf,rf,js⟩:=st (H t) (U t) (fun i=>(hjets t tr i).1)
    exact ⟨f,cf,rf,js,physical_total_energy_eq b 5 (U t) f rf (fun α=>J α (H t)) js⟩
  have Y0:Y 0≤D:=by
    obtain ⟨f,cf,rf,_,_,eq⟩:=physical 0 (by simpa using ht)
    have e:f=f₀:=(cf.continuous.ae_eq_iff_eq volX cf₀).mp (rf.symm.trans rf₀)
    simpa only [eq,e] using data
  have dy(t:ℝ)(tr:|t|<T):DifferentiableAt ℝ Y t:=by
    have d:HasDerivAt H (fun i=>gain (coordinate i (G t))) t:=hasDerivAt_pi.2 (fun i=>(hjets t tr i).2)
    apply HasDerivAt.differentiableAt
    exact HasDerivAt.fun_sum (fun α _=>((J α).hasFDerivAt.comp_hasDerivAt t d).norm_sq)
  have dyBound(t:ℝ)(tr:|t|<T)(fence:Y t≤D+1):|deriv Y t|≤C*(1+(D+1)):=by
    obtain ⟨f,cf,rf,js,nu,_⟩:=physical t tr
    let v:=fun i=>gain (coordinate i (U t))
    obtain ⟨w,sw,rw',_⟩:=native_vector_representative b N (S (U t)) v (represents (U t))
    have z:=control N n5 S con comm (U t) (H t) v f w cf.continuous sw.continuous rf rw'
      (fun i=>(hjets t tr i).1) (represents (U t)) (fun α=>J α (H t)) js
    have low (x:X) (_:x∈K) (j:ℕ) (hj:j≤3) (a:Fin j→Fin 3):‖frameJet b w x a‖≤B:=by
      let α:FrameIndex 3 5:=⟨⟨j,by omega⟩,a⟩
      have hh:‖frameJet b w x a‖^2≤L*Y t:=z.2.2 α (by change j+2≤5;omega) x
      have vb:=hh.trans (mul_le_mul_of_nonneg_left fence l0)
      dsimp only [B];nlinarith [sq_nonneg (‖frameJet b w x a‖-1)]
    obtain ⟨r,dr,bd⟩:=rate t tr.le H (fun i=>gain (coordinate i (G t))) v (U t) (G t) (P (U t)) w
      (fun i=>(hjets t tr i).2) (fun i=>(hjets t tr i).1) (represents (G t)) (represents (U t)) sw.continuous rw'
      (vals (U t)) (ders (U t)) (raw t tr (scalarNorm _ (nu.trans fence))) low (off t w)
    have rr:deriv Y t=r:=dr.deriv
    rw [rr];exact bd.trans (mul_le_mul_of_nonneg_left (add_le_add_right fence 1) c0)
  intro t tl
  have tr:=lt_of_le_of_lt tl dt
  obtain ⟨f,cf,rf,_,nu,eq⟩:=physical t tr
  have yh:=bar Y dy Y0 dyBound t tl
  have ok:‖U t‖≤R:=scalarNorm _ (nu.trans (yh.trans (by linarith)))
  exact ⟨ok,raw t tr ok,f,cf,rf,by rw [←eq];exact yh⟩

set_option maxHeartbeats 900000 in
/-- Construct nonlinear Friedrichs paths on a two-sided H⁵ interval common to the smoothing
parameters and data ball. The uncut physical equation holds there. -/
theorem constructed_friedrichs_common_interval (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃K₀:ℝ,0≤K₀ ∧ ∀(T:ℝ≥0),0<T→∀D:ℝ,0≤D→
    ∀(A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
      (Q:Set ((ℝ×X)×Val)),IsCompact Q→(∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)→
      (∀d,ContDiff ℝ 5 (A d))→ContDiff ℝ 5 g→(∀d p,(A d p).toLinearMap.IsSymmetric)→
    ∃δ:ℝ,0<δ ∧ δ<(T:ℝ) ∧ ∀N:ℕ,6≤N→∀h:ℝ,0<h→
      ∃R:FriedrichsFrame (ι:=ι) b (N+2) (((N+2:ℕ):ℝ)*h*K₀),
      ∀(u₀:Piv) (w:ι→Native (N+2)) (f₀:X→Val),Continuous f₀→⇑u₀=ᵐ[volX] f₀→
        (IsNativeLift w u₀)→
        (frameEnergy b f₀ 5)≤D→
      ∃(U G:ℝ→Piv) (H:ℝ→ι→Native (N+2)),U 0=u₀ ∧ (∀i,ContDiff ℝ 1 (fun s=>H s i)) ∧ H 0=w ∧
        ContinuousOn U (Icc (-δ) δ) ∧ ContinuousOn G (Icc (-δ) δ) ∧
        ∀t,|t|≤δ→HasDerivAt U (R.state (G t)) t ∧
        (⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),R.jet (U t) x)) ∧
        (∀i,physical (N+2) (H t i)=coordL2 i (U t) ∧
          HasDerivAt (fun s=>H s i) (R.gain (coordinate i (G t))) t) ∧
        ∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
          (frameEnergy b f 5)≤D+3/4 := by
  classical
  obtain ⟨K₀,k0,family⟩:=friedrichs_transport_cauchy (ι:=ι)
  refine ⟨K₀,k0,fun T ht D d0 A g a₀ Q cq outside sA sg symA=>?_⟩
  let K: Set X:=(fun p:((ℝ×X)×Val)=>p.1.2) '' Q
  have ck:IsCompact K:=cq.image (continuous_snd.comp continuous_fst)
  have off(t:ℝ)(f:X→Val)(x:X)(hx:x∉K):
      (∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0:=
    outside _ (fun h=>hx ⟨coefficientPhase t f x,h,rfl⟩)
  obtain ⟨R,δ,dp,small,all⟩:=friedrichs_base_interval ck b (T:ℝ) D (by exact_mod_cast ht) d0 A g a₀ sA sg symA off
  refine ⟨δ,dp,small,fun N n6 h hp=>?_⟩
  obtain ⟨frame,cauchy⟩:=family (N+1) (by omega) h hp (fun j=>b j)
  refine ⟨frame,fun u₀ w f₀ cf₀ r₀ lift₀ initial=>?_⟩
  obtain ⟨U,G,initialU,cu,cg,du,raw,high⟩:=cauchy A g (fun j=>(sA j).of_le (by norm_num))
    (sg.of_le (by norm_num)) a₀ Q cq outside R T ht u₀
  choose H smooth init lifts using (fun i=>high i (w i) (lift₀ i))
  let F:=fun t i=>H i t
  have F0:F 0=w:=funext init
  have domain(t:ℝ)(tr:|t|<(T:ℝ)):t∈Icc (-(T:ℝ)) T:=⟨(abs_lt.mp tr).1.le,(abs_lt.mp tr).2.le⟩
  have slab:=all N n6 frame U G F f₀
    cf₀ (initialU ▸ r₀) initial (fun t tr i=>lifts i t (domain t tr)) (fun t tr=>raw t (domain t tr))
  have sub:Icc (-δ) δ⊆Icc (-(T:ℝ)) T:=Icc_subset_Icc (neg_le_neg small.le) small.le
  refine ⟨U,G,F,initialU,smooth,F0,cu.mono sub,cg.mono sub,fun t tt=>?_⟩
  have tr:|t|<(T:ℝ):=lt_of_le_of_lt tt small
  have dt:HasDerivAt U (frame.state (G t)) t:=(du t (domain t tr)).hasDerivAt (Icc_mem_nhds (abs_lt.mp tr).1 (abs_lt.mp tr).2)
  exact ⟨dt,(slab t tt).2.1,(fun i=>lifts i t (domain t tr)),(slab t tt).2.2⟩
/-- The unsmoothed total L² energy controls the pointwise lower jets of the smoothed field. -/
theorem smoothed_lower_by_unsmoothed_energy (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ):
    ∃L:ℝ,0≤L ∧ ∀N:ℕ,k≤N→∀(S:Piv→L[ℝ]Piv),(∀z,‖S z‖≤‖z‖)→
    (CommutesWeak S)→
    ∀(u:Piv) (h h':ι→Native (N+2)) (f g:X→Val),Continuous f→Continuous g→
      ⇑u=ᵐ[volX] f→⇑(S u)=ᵐ[volX] g→
      (IsNativeLift h u)→(IsNativeLift h' (S u))→
      ∀α:FrameIndex 3 k,α.1.val+2≤k→∀x,‖frameJet b g x α.2‖^2≤
        L*(frameEnergy b f k) := by
  classical
  obtain ⟨L,l0,con⟩:=smoothing_energy_controls (ι:=ι) b k
  refine ⟨L,l0,fun N kn S ctr comm u h h' f g cf cg rep rep' hu hS=>?_⟩
  obtain ⟨_,mf⟩:=physical_graph_of_high_lift b N u h f cf rep hu
  let word:=fun (α:FrameIndex 3 k) (x:X)=>frameJet b f x α.2
  have m(α:FrameIndex 3 k):MemLp (word α) 2 volX:=mf α.1.val ((Nat.le_of_lt_succ α.1.isLt).trans kn) α.2
  let Z:=fun α=>(m α).toLp (word α)
  have rz(α:FrameIndex 3 k):⇑(Z α)=ᵐ[volX] word α:=(m α).coeFn_toLp
  have c:=con N kn S ctr comm u h h' f g cf cg rep rep' hu hS Z rz
  rw [←(physical_total_energy_eq b k u f rep Z rz).2]
  exact c.2.2

/-- Continuity extends the tame rate bound to both endpoints without shortening the slab. -/
theorem closed_tame_energy_bound (δ C D:ℝ) (dp:0<δ) (Y:ℝ→ℝ) (cy:Continuous Y)
    (y0:∀s,0≤Y s) (init:Y 0≤D)
    (rate:∀t,|t|<δ→∃r:ℝ,HasDerivAt Y r t ∧ |r|≤C*(1+Y t)):
    ∀t,|t|≤δ→Y t≤gronwallBound D (C*δ) (C*δ) 1 := by
  let M:=gronwallBound D (C*δ) (C*δ) 1
  have der(t:ℝ)(ht:|t|<δ):HasDerivAt Y (deriv Y t) t:=by
    obtain ⟨r,dr,_⟩:=rate t ht
    rwa [dr.deriv]
  have est(t:ℝ)(ht:|t|<δ):‖deriv Y t‖≤C*‖Y t‖+C:=by
    obtain ⟨r,dr,x⟩:=rate t ht
    rw [dr.deriv,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (y0 t)]
    linarith
  have ini:‖Y 0‖≤D:=by simpa [Real.norm_eq_abs,abs_of_nonneg (y0 0)] using init
  have op:=common_energy_gronwall δ C C D dp Y (deriv Y) der ini est
  have inc:Ioo (-δ) δ⊆{t|Y t≤M}:=fun t ht=>by
    simpa [Real.norm_eq_abs,abs_of_nonneg (y0 t),M] using op t (abs_lt.2 ht)
  have cls:closure (Ioo (-δ) δ)⊆{t|Y t≤M}:=closure_minimal inc (isClosed_le cy continuous_const)
  intro t tr
  apply cls
  rw [closure_Ioo (show -δ≠δ by linarith)]
  exact abs_le.mp tr

/-- A genuine physical nonlinear approximation, with derivative in L², actual
Sobolev component lifts, and all the stated physical energy estimates. -/
def HasFriedrichsPath (b:OrthonormalBasis (Fin 3) ℝ X) {N:ℕ} {ε:ℝ}
    (R:FriedrichsFrame (ι:=ι) b (N+2) ε) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val)
    (g:((ℝ×X)×Val)→Val) (δ:ℝ) (bound:ℕ→ℝ≥0) (u₀:Piv) (w:ι→Native (N+2)):Prop:=
  ∃(U G:ℝ→Piv) (H:ℝ→ι→Native (N+2)),U 0=u₀ ∧ (∀i,ContDiff ℝ 1 (fun s=>H s i)) ∧ H 0=w ∧
        ContinuousOn U (Icc (-δ) δ) ∧ ContinuousOn G (Icc (-δ) δ) ∧
        (∀t,|t|≤δ→HasDerivAt U (R.state (G t)) t ∧
          (⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),R.jet (U t) x)) ∧
          ∀i,physical (N+2) (H t i)=coordL2 i (U t) ∧
            HasDerivAt (fun s=>H s i) (R.gain (coordinate i (G t))) t) ∧
        ∀j:ℕ,5+j+1≤N→∀t,|t|≤δ→∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
          SquareIntegrableJets b f N ∧ frameEnergy b f (5+j)≤bound j

set_option maxHeartbeats 1000000 in
/-- Propagate one further energy of the same approximation; the previous order already controls
all low factors. -/
theorem physical_higher_energy_step {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (m:ℕ) (m5:5≤m) (δ D M:ℝ) (dp:0<δ) (m0:0≤M)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
    (sA:∀d,ContDiff ℝ (m+1:ℕ) (A d)) (sg:ContDiff ℝ (m+1:ℕ) g)
    (symA:∀d p,(A d p).toLinearMap.IsSymmetric)
    (off:∀t:ℝ,∀f:X→Val,∀x∉K,(∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0):
    ∃R:ℝ,0≤R ∧ ∀N:ℕ,m+2≤N→∀{ε:ℝ},∀frame:FriedrichsFrame (ι:=ι) b (N+2) ε,
      ∀(U G:ℝ→Piv) (H:ℝ→ι→Native (N+2)) (f₀:X→Val),Continuous H→Continuous f₀→⇑(U 0)=ᵐ[volX] f₀→
      (frameEnergy b f₀ (m+1))≤D→
      (∀t,|t|≤δ→∀i,physical (N+2) (H t i)=coordL2 i (U t) ∧
        HasDerivAt (fun s=>H s i) (frame.gain (coordinate i (G t))) t)→
      (∀t,|t|≤δ→⇑(G t)=ᵐ[volX] fun x=>spatialTransportRate A g ((t,x),frame.jet (U t) x))→
      (∀t,|t|≤δ→∃f:X→Val,Continuous f ∧ ⇑(U t)=ᵐ[volX] f ∧
        (frameEnergy b f m)≤M)→
      ∀t,|t|≤δ→∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
        (frameEnergy b f (m+1))≤R := by
  classical
  obtain ⟨L,l0,lowByPrev⟩:=smoothed_lower_by_unsmoothed_energy (ι:=ι) b m
  let B:=1+L*M
  have b0:0≤B:=by dsimp [B];positivity
  obtain ⟨C,c0,ops⟩:=physical_friedrichs_energy_operators ck b (m+1) (m-2) (by omega) (by omega)
    (by omega) δ B b0 A g a₀ sA sg symA
  let R:=max 0 (gronwallBound D (C*δ) (C*δ) 1)
  refine ⟨R,le_max_left _ _,fun N mn ε frame U G H f₀ ch cf₀ r₀ init high force prev=>?_⟩
  rcases frame with ⟨S,P,gain,cs,lift,vals,ders,_,comm⟩
  have con:=fun z=>(cs z).1
  have sym:=fun z=>(cs z).2
  obtain ⟨J,st,rate⟩:=ops N mn S con sym comm
  let Y:=fun t:ℝ=>∑α:FrameIndex 3 (m+1),‖J α (H t)‖^2
  have cy:Continuous Y:=by dsimp only [Y];fun_prop
  have y0(t:ℝ):0≤Y t:=sum_nonneg (fun _ _=>sq_nonneg _)
  have act(t:ℝ)(tf:|t|≤δ):∃f:X→Val,ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧
      Y t=(frameEnergy b f (m+1)):=by
    obtain ⟨f,cf,fr,jets⟩:=st (H t) (U t) (fun i=>(high t tf i).1)
    exact ⟨f,cf,fr,(physical_total_energy_eq b _ (U t) f fr _ jets).2⟩
  have Y0:Y 0≤D:=by
    obtain ⟨f,cf,fr,eq⟩:=act 0 (by simpa using dp.le)
    have e:f=f₀:=(cf.continuous.ae_eq_iff_eq volX cf₀).mp (fr.symm.trans r₀)
    simpa only [eq,e] using init
  have yRate(t:ℝ)(tr:|t|<δ):∃r:ℝ,HasDerivAt Y r t ∧ |r|≤C*(1+Y t):=by
    let v:=fun i=>gain (coordinate i (U t))
    obtain ⟨w,sw,rw',_⟩:=native_vector_representative b N (S (U t)) v (lift (U t))
    obtain ⟨f,cf,fr,lower⟩:=prev t tr.le
    have c:=lowByPrev N (by omega) S con comm (U t) (H t) v f w cf sw.continuous fr rw'
      (fun i=>(high t tr.le i).1) (lift (U t))
    have low(x:X)(_:x∈K)(j:ℕ)(hj:j≤m-2)(a:Fin j→Fin 3):‖frameJet b w x a‖≤B:=by
      let α:FrameIndex 3 m:=⟨⟨j,by omega⟩,a⟩
      have cap:‖frameJet b w x a‖^2≤L*M:=(c α (by change j+2≤m;omega) x).trans (mul_le_mul_of_nonneg_left lower l0)
      dsimp only [B];nlinarith [sq_nonneg (‖frameJet b w x a‖-1)]
    exact rate t tr.le H (fun i=>gain (coordinate i (G t))) v (U t) (G t) (P (U t)) w
      (fun i=>(high t tr.le i).2) (fun i=>(high t tr.le i).1) (lift (G t)) (lift (U t)) sw.continuous rw'
      (vals (U t)) (ders (U t)) (force t tr.le) low (off t w)
  have bound:=closed_tame_energy_bound δ C D dp Y cy y0 Y0 yRate
  intro t tr
  obtain ⟨f,cf,fr,eq⟩:=act t tr
  exact ⟨f,cf,fr,eq ▸ (bound t tr).trans (le_max_right _ _)⟩
set_option maxHeartbeats 1000000 in
/-- For the constructed paths, every fixed higher Sobolev energy is uniformly bounded on the same
H⁵ lifespan, independent of smoothing order and scale. -/
theorem constructed_friedrichs_all_orders (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃K₀:ℝ,0≤K₀ ∧ ∀(T:ℝ≥0),0<T→∀D:ℝ,0≤D→
    ∀(A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
      (Q:Set ((ℝ×X)×Val)),IsCompact Q→(∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)→
      (∀d,ContDiff ℝ ∞ (A d))→ContDiff ℝ ∞ g→(∀d p,(A d p).toLinearMap.IsSymmetric)→
    ∃δ:ℝ,0<δ ∧ δ<(T:ℝ) ∧ ∀initialBound:ℕ→ℝ,∃bound:ℕ→ℝ≥0,(bound 0:ℝ)=D+3/4 ∧ ∀N:ℕ,6≤N→∀h:ℝ,0<h→
      ∃R:FriedrichsFrame (ι:=ι) b (N+2) (((N+2:ℕ):ℝ)*h*K₀),
      ∀(u₀:Piv) (w:ι→Native (N+2)) (f₀:X→Val),Continuous f₀→⇑u₀=ᵐ[volX] f₀→
        (IsNativeLift w u₀)→
        (frameEnergy b f₀ 5)≤D→
        (∀j:ℕ,5+j+2≤N→(frameEnergy b f₀ (5+j+1))≤ initialBound j)→
      HasFriedrichsPath b R A g δ bound u₀ w := by
  classical
  obtain ⟨K₀,k0,build⟩:=constructed_friedrichs_common_interval (ι:=ι) b
  refine ⟨K₀,k0,fun T ht D d0 A g a₀ Q cq outside sA sg symA=>?_⟩
  obtain ⟨δ,dp,dt,base⟩:=build T ht D d0 A g a₀ Q cq outside
    (fun d=>(sA d).of_le (by simp)) (sg.of_le (by simp)) symA
  let K:Set X:=(fun p:((ℝ×X)×Val)=>p.1.2) '' Q
  have ck:IsCompact K:=cq.image (continuous_snd.comp continuous_fst)
  have off(t:ℝ)(f:X→Val)(x:X)(hx:x∉K):
      (∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0:=
    outside _ (fun h=>hx ⟨coefficientPhase t f x,h,rfl⟩)
  refine ⟨δ,dp,dt,fun B=>?_⟩
  let step:=fun (j:ℕ) (r:ℝ≥0)=>physical_higher_energy_step ck b (5+j) (by omega) δ (B j) (r:ℝ) dp r.property
      A g a₀ (fun d=>(sA d).of_le (by simp)) (sg.of_le (by simp)) symA off
  let next:=fun (j:ℕ) (r:ℝ≥0)=>(⟨(step j r).choose,(step j r).choose_spec.1⟩:ℝ≥0)
  let cap:ℕ→ℝ≥0:=Nat.rec ⟨D+3/4,by linarith⟩ next
  refine ⟨cap,rfl,fun N n6 h hp=>?_⟩
  obtain ⟨frame,run⟩:=base N n6 h hp
  refine ⟨frame,fun u₀ w f₀ cf₀ r₀ h₀ i₅ upper=>?_⟩
  obtain ⟨U,G,H,iv,sh,hiv,cu,cg,act⟩:=run u₀ w f₀ cf₀ r₀ h₀ i₅
  refine ⟨U,G,H,iv,sh,hiv,cu,cg,fun t tr=>⟨(act t tr).1,(act t tr).2.1,(act t tr).2.2.1⟩,?_⟩
  suffices bounded : ∀ j:ℕ,5+j+1≤N→∀t,|t|≤δ→∃f:X→Val,
      ContDiff ℝ N f ∧ ⇑(U t)=ᵐ[volX] f ∧ frameEnergy b f (5+j)≤(cap j).1 by
    intro j hj t ht
    obtain ⟨f,sf,rf,e⟩:=bounded j hj t ht
    exact ⟨f,sf,rf,(physical_graph_of_high_lift b N (U t) (H t) f sf.continuous rf
      (fun i=>((act t ht).2.2.1 i).1)).2,e⟩
  intro j
  induction j with
  | zero =>
    intro _ t tr
    exact (act t tr).2.2.2
  | succ j ih =>
    intro hN
    have n:5+j+2≤N:=by omega
    have cH:Continuous H:=continuous_pi (fun i=>(sh i).continuous)
    exact (step j (cap j)).choose_spec.2 N n frame
      U G H f₀ cH cf₀ (iv ▸ r₀) (upper j n) (fun t tr=>(act t tr).2.2.1) (fun t tr=>(act t tr).2.1)
      (fun t tr=>by obtain ⟨f,sf,fr,e⟩:=ih (by omega) t tr;exact ⟨f,sf.continuous,fr,e⟩)
/-- Smooth compactly supported data furnish every native initial lift, on the real slice. -/
theorem compact_smooth_initial_lifts (b:OrthonormalBasis (Fin 3) ℝ X)
    (f:X→Val) (sf:ContDiff ℝ ∞ f) (supp:HasCompactSupport f):
    ∃u:Piv,⇑u=ᵐ[volX] f ∧ ∀k,∃w:ι→Native k,IsNativeLift w u := by
  let hf:=sf.continuous.memLp_of_hasCompactSupport (p:=2) (μ:=volX) supp
  let u:=hf.toLp f
  have ru:⇑u=ᵐ[volX] f:=hf.coeFn_toLp
  refine ⟨u,ru,fun k=>?_⟩
  have jets:SquareIntegrableJets b f k:=by
    intro q _ a
    let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin q=>X) Val (fun i=>b (a i))
    have s:Continuous (iteratedFDeriv ℝ q f):=sf.continuous_iteratedFDeriv (by simp)
    exact ev.comp_memLp' (s.memLp_of_hasCompactSupport (supp.iteratedFDeriv q))
  obtain ⟨_,_,_,h,_⟩:=classical_system_native_graph b k u f (sf.of_le (by simp)) ru jets
  exact ⟨fun i=>(h i).choose,fun i=>(h i).choose_spec⟩

/-- Uniform nonlinear Friedrichs lifespan and all fixed high-order energies on ℝ³
for arbitrary smooth compactly supported real data. Only the H⁵ ball chooses the time.
The actual operator is chosen before the datum; no existence or Sobolev lifting is assumed.
Taylor §5.1, Lemma 5.1.A gives the base approximation estimate. Here a tame induction
propagates the higher energies on ℝ³. No unsmoothed solution is asserted. -/
theorem smooth_data_uniform_friedrichs (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃K:ℝ,0≤K ∧ ∀(T:ℝ≥0),0<T→∀D:ℝ,0≤D→
    ∀(A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val) (a₀:Fin 3→Val→L[ℝ]Val)
      (Q:Set ((ℝ×X)×Val)),IsCompact Q→(∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0)→
      (∀d,ContDiff ℝ ∞ (A d))→ContDiff ℝ ∞ g→(∀d p,(A d p).toLinearMap.IsSymmetric)→
    ∃δ:ℝ,0<δ ∧ δ<(T:ℝ) ∧ ∀B:ℕ→ℝ,∃bound:ℕ→ℝ≥0,(bound 0:ℝ)=D+3/4 ∧ ∀N:ℕ,6≤N→∀h:ℝ,0<h→
      ∃R:FriedrichsFrame (ι:=ι) b (N+2) (((N+2:ℕ):ℝ)*h*K),
      ∀f:X→Val,ContDiff ℝ ∞ f→HasCompactSupport f→frameEnergy b f 5≤D→
        (∀j:ℕ,5+j+2≤N→frameEnergy b f (5+j+1)≤B j)→
        ∃(u:Piv) (w:ι→Native (N+2)),⇑u=ᵐ[volX] f ∧ IsNativeLift w u ∧
          HasFriedrichsPath b R A g δ bound u w := by
  obtain ⟨K,k0,world⟩:=constructed_friedrichs_all_orders (ι:=ι) b
  refine ⟨K,k0,fun T ht D d0 A g a₀ Q cq off sa sg sym=>?_⟩
  obtain ⟨δ,dp,dt,hδ⟩:=world T ht D d0 A g a₀ Q cq off sa sg sym
  refine ⟨δ,dp,dt,fun B=>?_⟩
  obtain ⟨cap,base,hb⟩:=hδ B
  refine ⟨cap,base,fun N hn h hp=>?_⟩
  obtain ⟨R,hr⟩:=hb N hn h hp
  refine ⟨R,fun f sf supp hf₅ upper=>?_⟩
  obtain ⟨u,ru,all⟩:=compact_smooth_initial_lifts b f sf supp
  obtain ⟨w,rw⟩:=all (N+2)
  exact ⟨u,w,ru,rw,hr u w f sf.continuous ru rw hf₅ upper⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
