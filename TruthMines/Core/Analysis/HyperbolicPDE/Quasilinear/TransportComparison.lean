module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.FriedrichsDefect

/-! # The actual forcing and its differences in L² -/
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
set_option maxHeartbeats 850000 in
/-- Uniform real H¹ energy of the full *unregularized* transport forcing
evaluated at an actual smooth state. Constant backgrounds at infinity are
allowed. The next true spatial derivative enters only through the given
physical energy of order at least two. -/
theorem transport_first_energy_bound {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (T B:ℝ) (b0:0≤B) (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (sa:∀j,ContDiff ℝ 1 (A j)) (sg:ContDiff ℝ 1 g):
    ∃C:ℝ,0≤C ∧ ∀k:ℕ,2≤k→∀t:ℝ,|t|≤T→∀f:X→Val,ContDiff ℝ 2 f→
    (∀q≤2,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX)→
    (∀x∈K,∀q≤1,∀a:Fin q→Fin 3,‖frameJet b f x a‖≤B)→
    (∀x∉K,(∀d,A d (coefficientPhase t f x)=a₀ d) ∧ g (coefficientPhase t f x)=0)→
    let rhs:=fun x=>(∑d:Fin 3,A d (coefficientPhase t f x) (fderiv ℝ f x (b d)))+g (coefficientPhase t f x)
    ContDiff ℝ 1 rhs ∧ (∀q≤1,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b rhs x a) 2 volX) ∧
      frameEnergy b rhs 1≤C*(1+frameEnergy b f k) := by
  classical
  obtain ⟨D,d0,cap⟩:=system_coefficient_cap ck T B 1 A g sa sg
  obtain ⟨P,p0,work⟩:=principal_coefficient_work_bounds (ι:=ι) ck b T D B
  let M:=P+∑d,‖a₀ d‖
  have m0:0≤M:=add_nonneg p0 (sum_nonneg (fun _ _=>norm_nonneg _))
  have q1(α:FrameIndex 3 1):α.1.val≤1:=Nat.le_of_lt_succ α.1.isLt
  choose H h0 bound using (fun α:FrameIndex 3 1=>transport_source_decomposition (V:=Val) (Y:=Val) ck b
    α.1.val α.1.val le_rfl (by omega) T D B d0 b0)
  let c:=fun α:FrameIndex 3 1=>2*(9*M^2+H α)
  refine ⟨∑α,c α,sum_nonneg (fun i _=>by dsimp only [c]; have hh:=h0 i; positivity),fun k hk t ht f sf mf low off=>?_⟩
  let a:=fun d:Fin 3=>A d ∘ coefficientPhase t f
  let B':=g ∘ coefficientPhase t f
  let dF:=fun (j:Fin 3) x=>fderiv ℝ f x (b j)
  let rhs:=fun x=>(∑j:Fin 3,a j x (dF j x))+B' x
  let E:=frameEnergy b f k
  have e0:0≤E:=frameEnergy_nonneg _ _ _
  have sf':ContDiff ℝ 1 f:=sf.of_le (by norm_num)
  have ph:ContDiff ℝ 1 (coefficientPhase t f):=(contDiff_const.prodMk contDiff_id).prodMk sf'
  have ca(j:Fin 3):ContDiff ℝ 1 (a j):=(sa j).comp ph
  have cb:ContDiff ℝ 1 B':=sg.comp ph
  have df(j:Fin 3):ContDiff ℝ 1 (dF j):=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
  have sr:ContDiff ℝ 1 rhs:=(ContDiff.sum (fun j _=>(ca j).clm_apply (df j))).add cb
  have mr:=spatial_transport_jet_memLp ck (fun j=>b j) 1 f a B' a₀ sf ca cb off mf
  have fb(x:X)(hx:x∈K):‖f x‖≤B:=by
    simpa only [frameJet,iteratedFDeriv_zero_apply] using low x hx 0 (by decide) (Fin.elim0:Fin 0→Fin 3)
  have caps:=cap t ht f fb
  have mA(d:Fin 3)(x:X):‖a d x‖≤M:=by
    have w:=work t ht f (A d) (a₀ d) sf' (sa d) (fun y hy j hj=>(caps y hy j hj).1 d) low (fun y hy=>(off y hy).1 d)
    refine (w.2.1 x).trans (max_le ?_ ?_)
    · exact le_add_of_nonneg_right (sum_nonneg (fun _ _=>norm_nonneg _))
    · exact (single_le_sum (s:=univ) (f:=fun d=>‖a₀ d‖) (fun _ _=>norm_nonneg _) (mem_univ d)).trans (le_add_of_nonneg_left p0)
  have small(q:ℕ)(hq:q≤1)(z:Fin q→Fin 3):(∫x in K,‖frameJet b f x z‖^2 ∂volX)≤E:=by
    have m:=mf q (by omega) z
    exact (setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m)
      (.of_forall (fun _=>sq_nonneg _))).trans (frame_word_energy_le b f (by omega) z)
  have word(α:FrameIndex 3 1):(∫x,‖frameJet b rhs x α.2‖^2 ∂volX)≤c α*(1+E):=by
    let q:=α.1.val
    have qle:q≤1:=q1 α
    have sq:ContDiff ℝ (q+1:ℕ) f:=sf.of_le (by norm_cast;omega)
    obtain ⟨R,rr,rbd⟩:=bound α t ht f A g sq (fun j=>(sa j).of_le (by exact_mod_cast qle)) (sg.of_le (by exact_mod_cast qle))
      (fun x hx j hj=>caps x hx j (hj.trans qle)) (fun x hx j hj=>low x hx j (hj.trans qle))
      E e0 (fun j hj=>small j (hj.trans qle)) a₀ off α.2
    let F:=fun x=>frameJet b rhs x α.2
    let v:=fun (d:Fin 3) x=>frameJet b f x (Fin.snoc α.2 d)
    let V:=fun x=>∑d:Fin 3,‖v d x‖^2
    have mg(d:Fin 3):MemLp (v d) 2 volX:=mf (q+1) (by omega) _
    have iv(d:Fin 3):Integrable (fun x=>‖v d x‖^2) volX:=(memLp_two_iff_integrable_sq_norm (mg d).aestronglyMeasurable).1 (mg d)
    have iV:Integrable V volX:=integrable_finsetSum _ (fun d _=>iv d)
    have iR:Integrable (fun x=>‖R x‖^2) volX:=(memLp_two_iff_integrable_sq_norm (Lp.memLp R).aestronglyMeasurable).1 (Lp.memLp R)
    have mF:=mr q qle α.2
    have iF:Integrable (fun x=>‖F x‖^2) volX:=(memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).1 mF
    have dv(d:Fin 3)(x:X): fderiv ℝ (fun y=>frameJet b f y α.2) x (b d)=v d x:=
      (directional_frame_commutes b (b d) q f sq α.2 x).trans (differentiated_frameJet b d q f sq x α.2)
    have pt:∀ᵐx ∂volX,‖F x‖^2≤2*(3*M^2*V x+‖R x‖^2):=by
      filter_upwards [rr] with x hx
      change R x=F x-∑d:Fin 3,a d x (fderiv ℝ (fun y=>frameJet b f y α.2) x (b d)) at hx
      simp_rw [dv] at hx
      have eq:F x=(∑d:Fin 3,a d x (v d x))+R x:=by rw [hx];abel
      let s:=∑d:Fin 3,‖v d x‖
      have pm:‖∑d:Fin 3,a d x (v d x)‖≤M*s:=by
        rw [mul_sum]
        exact (norm_sum_le _ _).trans (sum_le_sum (fun d _=>
          ((a d x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (mA d x) (norm_nonneg _))))
      have plain:‖F x‖≤M*s+‖R x‖:=by rw [eq];exact (norm_add_le _ _).trans (add_le_add_left pm _)
      have cs:s^2≤3*V x:=by
        simpa only [s,V,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun d:Fin 3=>‖v d x‖))
      have csm:=mul_le_mul_of_nonneg_left cs (sq_nonneg M)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) plain 2,sq_nonneg (M*s-‖R x‖)]
    have loc:(∫x,V x ∂volX)≤3*E:=by
      rw [show (∫x,V x ∂volX)=∑d:Fin 3,∫x,‖v d x‖^2 ∂volX from integral_finsetSum _ (fun d _=>iv d)]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s:=univ) (fun (d:Fin 3) _=>frame_word_energy_le b f (q:=q+1) (k:=k) (by omega) (Fin.snoc α.2 d))
    have er:(∫x,‖R x‖^2 ∂volX)=‖R‖^2:=by rw [←real_inner_self_eq_norm_sq R,L2.inner_def];simp only [real_inner_self_eq_norm_sq]
    have st:=integral_mono_ae iF (((iV.const_mul (3*M^2)).add iR).const_mul 2) pt
    change (∫x,‖F x‖^2 ∂volX) ≤ (∫x,2*(3*M^2*V x+‖R x‖^2) ∂volX) at st
    rw [integral_const_mul,integral_add (iV.const_mul _) iR,integral_const_mul,er] at st
    exact st.trans (by dsimp only [c];nlinarith [mul_le_mul_of_nonneg_left loc (by positivity:0≤3*M^2),sq_nonneg M])
  refine ⟨sr,mr,?_⟩
  rw [sum_mul]
  exact sum_le_sum (fun α _=>word α)

/-- Lift an a.e. pointwise multiplier bound to an actual L² source, keeping
its norm bound with the same real constant. -/
theorem dominated_physical_source (u:Piv) (v F:X→Val) (rep:⇑u=ᵐ[volX] v)
    (meas:AEStronglyMeasurable F volX) (c:ℝ) (c0:0≤c)
    (le:∀ᵐx ∂volX,‖F x‖≤c*‖v x‖):
    ∃R:Piv,⇑R=ᵐ[volX] F ∧ ‖R‖≤c*‖u‖ := by
  have h:∀ᵐx ∂volX,‖F x‖≤c*‖u x‖:=by filter_upwards [rep,le] with x e s; rwa [e]
  have m:MemLp F 2 volX:=(Lp.memLp u).of_le_mul meas h
  let R:=m.toLp F
  have r:⇑R=ᵐ[volX] F:=m.coeFn_toLp
  refine ⟨R,r,?_⟩
  calc
    ‖R‖ ≤ ‖c • u‖:=Lp.norm_le_norm_of_ae_le (by
      filter_upwards [r,h,Lp.coeFn_smul c u] with x eq bound sm
      simpa only [eq,sm,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg c0] using bound)
    _ = c*‖u‖:=by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg c0]
/-- A C¹ compact perturbation of a constant coefficient is globally bounded
and globally Lipschitz, including off the compact core. No bound on the field
or its range is needed for the comparison of two coefficient values. -/
theorem compact_coefficient_global {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F:((ℝ×X)×Val)→W) (sF:ContDiff ℝ 1 F) (a:W)
    (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q) (off:∀p∉Q,F p=a):
    ∃M:ℝ,0≤M ∧ (∀p,‖F p‖≤M) ∧ ∃L:ℝ≥0,LipschitzWith L F ∧
      ∀t:ℝ,∀x:X,∀z w:Val,‖F ((t,x),z)-F ((t,x),w)‖≤(L:ℝ)*‖z-w‖ := by
  obtain ⟨B,cap⟩:=cq.bddAbove_image sF.continuous.norm.continuousOn
  obtain ⟨D,der⟩:=cq.bddAbove_image (sF.continuous_fderiv (by norm_num)).norm.continuousOn
  let L:ℝ≥0:=⟨max 0 D,le_max_left _ _⟩
  have dl(p:((ℝ×X)×Val)):‖fderiv ℝ F p‖₊≤L:=by
    change ‖fderiv ℝ F p‖≤max 0 D
    by_cases h:p∈Q
    · exact (der ⟨p,h,rfl⟩).trans (le_max_right _ _)
    · have loc:F=ᶠ[nhds p] fun _=>a:=by
        filter_upwards [cq.isClosed.isOpen_compl.mem_nhds h] with y hy
        exact off y hy
      rw [loc.fderiv_eq,(hasFDerivAt_const a p).fderiv,norm_zero];exact le_max_left _ _
  have lip:LipschitzWith L F:=lipschitzWith_of_nnnorm_fderiv_le (sF.differentiable (by norm_num)) dl
  refine ⟨max B ‖a‖,(norm_nonneg _).trans (le_max_right _ _),fun p=>?_,L,lip,fun t x z w=>?_⟩
  · by_cases h:p∈Q
    · exact (cap ⟨p,h,rfl⟩).trans (le_max_left _ _)
    · rw [off _ h];exact le_max_right _ _
  · simpa [Prod.dist_eq,dist_eq_norm] using lip.dist_le_mul ((t,x),z) ((t,x),w)

/-- Transfer bounded physical principal multipliers to L², retaining both each
directional flux and the joint three-direction norm estimate. -/
theorem bounded_principal_fluxes (a:Fin 3→X→Val→L[ℝ]Val) (ca:∀d,Continuous (a d))
    (M:ℝ) (m0:0≤M) (bd:∀d x,‖a d x‖≤M) (v:Fin 3→Piv) (w:Fin 3→X→Val)
    (cw:∀d,Continuous (w d)) (rep:∀d,⇑(v d)=ᵐ[volX] w d):
    ∃P:Fin 3→Piv,(∀d,⇑(P d)=ᵐ[volX] (fun x=>a d x (w d x)) ∧ ‖P d‖≤M*‖v d‖) ∧
      ‖∑d,P d‖^2≤3*M^2*∑d,‖v d‖^2 := by
  classical
  have build(d:Fin 3):∃p:Piv,⇑p=ᵐ[volX] (fun x=>a d x (w d x)) ∧ ‖p‖≤M*‖v d‖:=
    dominated_physical_source (v d) (w d) _ (rep d) (((ca d).clm_apply (cw d)).aestronglyMeasurable)
      M m0 (.of_forall fun x=>((a d x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd d x) (norm_nonneg _)))
  choose P pr small using build
  refine ⟨P,fun d=>⟨pr d,small d⟩,?_⟩
  have sub:‖∑d,P d‖≤M*∑d,‖v d‖:=by
    rw [mul_sum];exact (norm_sum_le _ _).trans (sum_le_sum fun d _=>small d)
  have cs:(∑d,‖v d‖)^2≤3*∑d,‖v d‖^2:=by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun d=>‖v d‖))
  have ss:=pow_le_pow_left₀ (norm_nonneg _) sub 2
  rw [mul_pow] at ss
  nlinarith [mul_le_mul_of_nonneg_left cs (sq_nonneg M)]

/-- Two genuine quasilinear spatial rates differ by the principal derivative of
the difference plus a real L² remainder bounded by the *undifferentiated*
state difference. This is the lossless comparison form, not a Lipschitz estimate
of the whole first-order operator in L². -/
theorem physical_transport_difference (b:Fin 3→X)
    (A:Fin 3→((ℝ×X)×Val)→Val→L[ℝ]Val) (g:((ℝ×X)×Val)→Val)
    (a₀:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)) (cq:IsCompact Q)
    (off:∀p∉Q,(∀d,A d p=a₀ d) ∧ g p=0) (sa:∀d,ContDiff ℝ 1 (A d)) (sg:ContDiff ℝ 1 g) (B:ℝ) (b0:0≤B):
    ∃C:ℝ,0≤C ∧ ∀t:ℝ,∀(u v:Piv) (f h:X→Val),ContDiff ℝ 1 f→ContDiff ℝ 1 h→
    ⇑u=ᵐ[volX] f→⇑v=ᵐ[volX] h→(∀d x,‖fderiv ℝ h x (b d)‖≤B)→
    let rate:=fun (w:X→Val) x=>(∑d:Fin 3,A d (coefficientPhase t w x) (fderiv ℝ w x (b d)))+g (coefficientPhase t w x)
    ∃R:Piv,‖R‖≤C*‖u-v‖ ∧ ∀ᵐx ∂volX,rate f x-rate h x=
      (∑d:Fin 3,A d (coefficientPhase t f x) (fderiv ℝ f x (b d)-fderiv ℝ h x (b d)))+R x := by
  classical
  choose M m0 bound L lip caps using (fun d=>compact_coefficient_global (A d) (sa d) (a₀ d) Q cq (fun p hp=>(off p hp).1 d))
  obtain ⟨_,_,_,K,_,sgl⟩:=compact_coefficient_global g sg 0 Q cq (fun p hp=>(off p hp).2)
  let C:ℝ:=(∑d:Fin 3,(L d:ℝ)*B)+(K:ℝ)
  have c0:0≤C:=add_nonneg (sum_nonneg (fun d _=>mul_nonneg (L d).coe_nonneg b0)) K.coe_nonneg
  refine ⟨C,c0,fun t u v f h sf sh ru rv low=>?_⟩
  let F:=fun d:Fin 3=>A d ∘ coefficientPhase t f
  let H:=fun d:Fin 3=>A d ∘ coefficientPhase t h
  let w:=fun d:Fin 3=>fun x=>fderiv ℝ h x (b d)
  let Ls:=fun x=>g (coefficientPhase t f x)-g (coefficientPhase t h x)
  let Rf:=fun x=>(∑d:Fin 3,(F d x-H d x) (w d x))+Ls x
  have pf:Continuous (coefficientPhase t f):=(continuous_const.prodMk continuous_id).prodMk sf.continuous
  have ph:Continuous (coefficientPhase t h):=(continuous_const.prodMk continuous_id).prodMk sh.continuous
  have cw(d:Fin 3):Continuous (w d):=(sh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have rc:Continuous Rf:=(continuous_finsetSum _ (fun d _=>
    (((sa d).continuous.comp pf).sub ((sa d).continuous.comp ph)).clm_apply (cw d))).add
    ((sg.continuous.comp pf).sub (sg.continuous.comp ph))
  have rr:⇑(u-v)=ᵐ[volX] fun x=>f x-h x:=by
    filter_upwards [Lp.coeFn_sub u v,ru,rv] with x e a b;rw [e,Pi.sub_apply,a,b]
  have pt(x:X):‖Rf x‖≤C*‖f x-h x‖:=by
    have single(d:Fin 3):‖(F d x-H d x) (w d x)‖≤((L d:ℝ)*B)*‖f x-h x‖:=by
      have p:=caps d t x (f x) (h x)
      calc
        _ ≤ ‖F d x-H d x‖*‖w d x‖:=(F d x-H d x).le_opNorm _
        _ ≤ ((L d:ℝ)*‖f x-h x‖)*B:=mul_le_mul p (low d x) (norm_nonneg _) (mul_nonneg (L d).coe_nonneg (norm_nonneg _))
        _ = _:=by ring
    have hsum:‖∑d:Fin 3,(F d x-H d x) (w d x)‖≤(∑d:Fin 3,(L d:ℝ)*B)*‖f x-h x‖:=by
      rw [sum_mul];exact (norm_sum_le _ _).trans (sum_le_sum fun d _=>single d)
    calc
      _ ≤ ‖∑d:Fin 3,(F d x-H d x) (w d x)‖+‖Ls x‖:=norm_add_le _ _
      _ ≤ (∑d:Fin 3,(L d:ℝ)*B)*‖f x-h x‖+(K:ℝ)*‖f x-h x‖:=add_le_add hsum (sgl t x (f x) (h x))
      _ = _:=by rw [←add_mul]
  obtain ⟨R,ar,bd⟩:=dominated_physical_source (u-v) _ Rf rr rc.aestronglyMeasurable C c0 (.of_forall pt)
  refine ⟨R,bd,?_⟩
  filter_upwards [ar] with x hx
  rw [hx]
  dsimp only [Rf,F,H,w,Ls,Function.comp_apply]
  simp only [map_sub,sub_apply,sum_sub_distrib]
  abel

/-- Componentwise commutation with the self-adjoint contraction yields an
actual contraction on the full physical derivative energy. -/
theorem smoothed_frameEnergy_le (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ)
    (S:Piv→L[ℝ]Piv) (con:∀z,‖S z‖≤‖z‖)
    (comm:∀(u v:Piv) (i:ι) (e:X) (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ∂_{e} (embed (coordinate i u):𝓢'(X,ℂ))=(embed (coordinate i v):𝓢'(X,ℂ))→
      ∂_{e} (embed (coordinate i (S u)):𝓢'(X,ℂ))=(embed (coordinate i (S v)):𝓢'(X,ℂ)))
    (u:Piv) (f g:X→Val) (sf:ContDiff ℝ k f) (sg:ContDiff ℝ k g) (rf:⇑u=ᵐ[volX] f) (rg:⇑(S u)=ᵐ[volX] g)
    (mf:∀q≤k,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX)
    (mg:∀q≤k,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b g x a) 2 volX):
    frameEnergy b g k≤frameEnergy b f k := by
  classical
  let z:=fun α:FrameIndex 3 k=>(mf α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2).toLp (fun x=>frameJet b f x α.2)
  have rz(α:FrameIndex 3 k):⇑(z α)=ᵐ[volX] fun x=>frameJet b f x α.2:=(mf α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2).coeFn_toLp
  have c:=regularized_ordered_jets_contract b k S con comm u f g sf sg rf rg mf mg
  have eq:(∑α,‖z α‖^2)=frameEnergy b f k:=(physical_total_energy_eq b k u f rf z rz).2
  rw [←eq];exact sum_le_sum (fun α _=>(c α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2 (z α) (rz α)).2)

/-- One H⁵ energy ceiling controls the bounded pointwise value and the true
first three levels of spatial derivatives for every genuine high Sobolev lift. -/
theorem base_pointwise_ceiling (b:OrthonormalBasis (Fin 3) ℝ X) (E:ℝ) (e0:0≤E):
    ∃B:ℝ,0≤B ∧ ∀N:ℕ,5≤N→∀(u:Piv) (w:ι→H^{((N+2:ℕ):ℝ)}(X)) (f:X→Val),
      Continuous f→⇑u=ᵐ[volX] f→(∀i,physical (N+2) (w i)=embed (coordinate i u))→frameEnergy b f 5≤E→
      ∀x,∀q≤3,∀a:Fin q→Fin 3,‖frameJet b f x a‖≤B := by
  obtain ⟨L,l0,low⟩:=lower_jets_by_true_energy (ι:=ι) b 5
  refine ⟨1+L*E,by positivity,fun N kn u w f cf rf hu cap x q hq a=>?_⟩
  let α:FrameIndex 3 5:=⟨⟨q,by omega⟩,a⟩
  have h:‖frameJet b f x a‖^2≤L*frameEnergy b f 5:=low N kn u w f cf rf hu α (by change q+2≤5;omega) x
  have r:=h.trans (mul_le_mul_of_nonneg_left cap l0)
  nlinarith [sq_nonneg (‖frameJet b f x a‖-1)]

theorem three_norm_sq_bound (x y z:Piv):‖x+y+z‖^2≤3*(‖x‖^2+‖y‖^2+‖z‖^2):=by
  let v:Fin 3→Piv:=![x,y,z]
  have a:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (s:=univ) (f:=v)) 2
  have c:=sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i=>‖v i‖)
  simpa [v,Fin.sum_univ_three,add_assoc] using a.trans c
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
