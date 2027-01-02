module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalEnergyDistanceBound
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinAtContact
import Mathlib.Tactic

/-! # Bernstein comparison on the true compact-completion area ball.
A positive maximum cannot occur at the radius, the horizon, or an interior
upper distance contact. No smoothness of the distance or Voronoi frontier
is imposed. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Prolate Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "Bπ" => (Set.prod (univ:Set ℝ) (Ioo (0:ℝ) Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

set_option maxHeartbeats 1200000 in
theorem bernstein_on_area_ball {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ C R K c₀:ℝ}(hm:0<μ)(hΛ:0≤Λ)(C0:0<C)(R0:0<R)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    (kreg:ContDiffOn ℝ ∞ F.k Bπ)
    (pos:∀q∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial q)
    (edge0:∀q∈Dπ,q.2=0→F.axial q=0)(edgeπ:∀q∈Dπ,q.2=Real.pi→F.axial q=0)
    (left:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*0-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y))
    (Vreg:ContDiffOn ℝ ∞ F.axial Ωπ)(Yreg:ContDiffOn ℝ ∞ F.twist Ωπ)
    (xr:ContDiffOn ℝ ∞ (bernsteinX R μ F) Bπ)(yr:ContDiffOn ℝ ∞ (bernsteinY R μ F) Bπ)
    (ηr:ContDiffOn ℝ ∞ (normalizedTwist F c₀ (-2)) Bπ)
    (xleft:∀x y:ℝ,y∈Ioo 0 Real.pi→bernsteinX R μ F (2*0-x,y)=bernsteinX R μ F (x,y))
    (xright:∀x y:ℝ,y∈Ioo 0 Real.pi→bernsteinX R μ F (2*Real.pi-x,y)=bernsteinX R μ F (x,y))
    (yleft:∀x y:ℝ,y∈Ioo 0 Real.pi→bernsteinY R μ F (2*0-x,y)=bernsteinY R μ F (x,y))
    (yright:∀x y:ℝ,y∈Ioo 0 Real.pi→bernsteinY R μ F (2*Real.pi-x,y)=bernsteinY R μ F (x,y))
    (ηleft:∀x y:ℝ,y∈Ioo 0 Real.pi→normalizedTwist F c₀ (-2) (2*0-x,y)=normalizedTwist F c₀ (-2) (x,y))
    (ηright:∀x y:ℝ,y∈Ioo 0 Real.pi→normalizedTwist F c₀ (-2) (2*Real.pi-x,y)=normalizedTwist F c₀ (-2) (x,y))
    {p:Plane}(hp:p∈Ωπ)(Rd:R<nearestRodDistance μ F p)(K0:0≤K)
    (small:∀q∈Ωπ,finiteAreaDistance μ F Dπ p q≤R→
      bernsteinX R μ F q≤1/20∧bernsteinY R μ F q≤1/5)
    (etabound:∀q∈Dπ,q.2∈Ioo 0 Real.pi→finiteAreaDistance μ F Dπ p q≤R→
      |normalizedTwist F c₀ (-2) q|≤K):
    bernsteinY R μ F p≤46*K^2:=by
  let d:=nearestRodDistance μ F p
  let dist:=finiteAreaDistance μ F Dπ p
  let x:=bernsteinX R μ F
  let y:=bernsteinY R μ F
  let eta:=normalizedTwist F c₀ (-2)
  let E:=fun q=>(3/2+x q)*y q/R^4
  let B:=fun q=>69*(eta q)^2
  let G:=fun q=>E q*(R^2-(dist q)^2)^2+B q
  have x0(q:Plane):0≤x q:=mul_nonneg (sq_nonneg R) (gradSq_nonneg _ _ _ _)
  have y0(q:Plane):0≤y q:=mul_nonneg (sq_nonneg R) (spinSq_nonneg _ _ _)
  have m0(q:Plane):0<3/2+x q:=by have H:=x0 q;linarith
  have E0(q:Plane):0≤E q:=div_nonneg (mul_nonneg (m0 q).le (y0 q)) (pow_nonneg R0.le 4)
  have Er:ContDiffOn ℝ ∞ E Bπ:=((contDiffOn_const.add xr).mul yr).div contDiffOn_const (fun _ _=>pow_ne_zero 4 R0.ne')
  have Br:ContDiffOn ℝ ∞ B Bπ:=contDiffOn_const.mul (ηr.pow 2)
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have hF:=cont.continuousOn (s:=Dπ)
  have Oo:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have Bo:IsOpen Bπ:=isOpen_univ.prod isOpen_Ioo
  have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have OB:Ωπ⊆Bπ:=fun z hz=>⟨mem_univ _,hz.2⟩
  have pD:p∈Dπ:=OD hp
  have zero:dist p=0:=by unfold dist finiteAreaDistance;rw [areaDistance_self pD];rfl
  have dc:ContinuousOn dist Dπ:=continuous_finiteAreaDistance cv cp hF pD
  letI:CompactSpace Dπ:=isCompact_iff_compactSpace.mp cp
  let A:Set Dπ:={q|dist q.val≤R}
  have cd:Continuous (fun q:Dπ=>dist q.val):=dc.comp_continuous continuous_subtype_val (fun q=>q.property)
  have ac:IsCompact A:=(isClosed_le cd continuous_const).isCompact
  have pb:(⟨p,pD⟩:Dπ)∈A:=by change dist p≤R;rw [zero];exact R0.le
  have axisfree(q:Plane)(hq:q∈Dπ)(cut:dist q≤R):q.2∈Ioo 0 Real.pi:=by
    have nr:0≤dist q:=ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le nr with z0|r0
    · have eq:=rod_distance_separates_regular hm C0 cont density pD hq hp.2 z0.symm
      exact eq ▸ hp.2
    · obtain ⟨γ,J,Jo,inc,qs,q0,qr,img,height,inter,geo,unit,acc⟩:=
        regular_ball_minimizer hm C0 cont density kreg pos edge0 edgeπ left right hp hq r0 (cut.trans_lt Rd)
      exact qr ▸ height _ ⟨r0.le,le_rfl⟩
  have Amap:MapsTo (fun q:Dπ=>q.val) A Bπ:=fun q hq=>⟨mem_univ _,axisfree q.val q.property hq⟩
  have Ec:ContinuousOn (fun q:Dπ=>E q.val) A:=Er.continuousOn.comp continuous_subtype_val.continuousOn Amap
  have Bc:ContinuousOn (fun q:Dπ=>B q.val) A:=Br.continuousOn.comp continuous_subtype_val.continuousOn Amap
  have GC:ContinuousOn (fun q:Dπ=>G q.val) A:=(Ec.mul ((continuousOn_const.sub (cd.continuousOn.pow 2)).pow 2)).add Bc
  obtain ⟨m,mb,mx⟩:=ac.exists_isMaxOn ⟨_,pb⟩ GC
  let q:=m.val
  let r:=dist q
  have qD:q∈Dπ:=m.property
  have rR:r≤R:=mb
  have r0:0≤r:=ENNReal.toReal_nonneg
  have Mx(w:Plane)(hw:w∈Dπ)(wr:dist w≤R):G w≤G q:=mx (show (⟨w,hw⟩:Dπ)∈A from wr)
  have bb(w:Plane)(hw:w∈Dπ)(wr:dist w≤R):B w≤69*K^2:=by
    have H:=etabound w hw (axisfree w hw wr) wr
    have E: (eta w)^2≤K^2:=by rw [←sq_abs];exact (sq_le_sq₀ (abs_nonneg _) K0).mpr H
    exact mul_le_mul_of_nonneg_left E (by norm_num)
  have goalG:G q≤69*K^2:=by
    by_contra! big
    have product:0<E q*(R^2-r^2)^2:=by
      have H:=bb q qD rR;change 69*K^2<E q*(R^2-r^2)^2+B q at big
      linarith only [H,big]
    have eq0:0<E q:=pos_of_mul_pos_left product (sq_nonneg _)
    have rlt:r<R:=by
      rcases lt_or_eq_of_le rR with h|h
      · exact h
      · rw [h,sub_self,zero_pow (by norm_num),mul_zero] at product;exact (lt_irrefl _ product).elim
    have yq:0<y q:=by
      by_contra! bad
      have H: E q≤0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (m0 q).le bad) (pow_nonneg R0.le _)
      exact eq0.not_ge H
    obtain ⟨U,qint,Hval,Hreg,Hupper,Hlap,Hgrad⟩:=native_ball_support_at_cutoff_plus_max (E:=E) (B:=B)
      hm hΛ C0 S shiftEq every cont density kreg pos edge0 edgeπ left right Er
      (fun a b hb=>by dsimp [E,x,y];rw [xleft a b hb,yleft a b hb])
      (fun a b hb=>by dsimp [E,x,y];rw [xright a b hb,yright a b hb]) Br
      (fun a b hb=>by dsimp [B,eta];rw [ηleft a b hb])
      (fun a b hb=>by dsimp [B,eta];rw [ηright a b hb]) hp qD R0 Rd rlt eq0 Mx
    have Uval:U q=r^2:=Hval
    have Ult:U q<R^2:=by rw [Uval];nlinarith only [mul_pos (sub_pos.mpr rlt) (add_pos_of_pos_of_nonneg R0 r0)]
    let z:=fun w=> (-1/R^2)*U w+1
    have zs:ContDiffAt ℝ 2 z q:=(contDiffAt_const.mul Hreg).add contDiffAt_const
    have xs:ContDiffAt ℝ 2 x q:=(xr.contDiffAt (Bo.mem_nhds (OB qint))).of_le (by simp)
    have ys:ContDiffAt ℝ 2 y q:=(yr.contDiffAt (Bo.mem_nhds (OB qint))).of_le (by simp)
    have etas:ContDiffAt ℝ 2 eta q:=(ηr.contDiffAt (Bo.mem_nhds (OB qint))).of_le (by simp)
    have formula(w:Plane):bernsteinTest x y z eta w=E w*(R^2-U w)^2+B w:=by
      unfold bernsteinTest z E B
      field_simp [R0.ne'];ring
    have testMax:IsLocalMax (bernsteinTest x y z eta) q:=by
      filter_upwards [Hupper,Hreg.continuousAt.tendsto.eventually (Iio_mem_nhds Ult),Oo.mem_nhds qint] with w sup hu hw
      have dr:dist w≤R:=by
        by_contra! bad
        have D0:0≤dist w:=ENNReal.toReal_nonneg
        nlinarith only [sup,hu,mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg R0 D0)]
      have sqle:(R^2-U w)^2≤(R^2-(dist w)^2)^2:=
        (sq_le_sq₀ (sub_pos.mpr hu).le (by linarith only [hu,sup])).2 (by linarith only [sup])
      calc bernsteinTest x y z eta w=E w*(R^2-U w)^2+B w:=formula _
           _≤G w:=add_le_add (mul_le_mul_of_nonneg_left sqle (E0 _)) le_rfl
           _≤G q:=Mx w (OD hw) dr
           _=bernsteinTest x y z eta q:=by rw [formula,Uval]
    obtain ⟨t,ht,⟨P⟩⟩:=every q qint
    have V3:ContDiffAt ℝ 3 F.axial (proj (c t)):=by rw [ht];exact (Vreg.contDiffAt (Oo.mem_nhds qint)).of_le (by simp)
    have Y3:ContDiffAt ℝ 3 F.twist (proj (c t)):=by rw [ht];exact (Yreg.contDiffAt (Oo.mem_nhds qint)).of_le (by simp)
    have J0:0<spinSq μ F (proj (c t)):=by
      rw [ht];exact pos_of_mul_pos_right yq (sq_nonneg R)
    obtain ⟨u,H,n,u0,H0,n0,xe,yp,lx,ly,nx,ny⟩:=bernstein_norms hm hΛ R0 P S shiftEq V3 Y3 J0
    simp only [ht] at xe yp lx ly nx ny
    have nbh:=Oo.mem_nhds qint
    have dρ:DifferentiableAt ℝ (orbitRadius F) q:=((S.Ureg.contDiffAt nbh).mul (S.Vreg.contDiffAt nbh)).differentiableAt (by norm_num)
    obtain ⟨lp,vp⟩:=S.positive q qint
    have nr:orbitRadius F q≠0:=mul_ne_zero lp.ne' vp.ne'
    have A:scale F.k q=(areaScale F q)⁻¹:=by unfold scale areaScale;rw [show (-2:ℝ)*F.k q=-(2*F.k q) by ring,Real.exp_neg]
    have lz:-6≤scaledLap R μ F z q:=by
      have E:=scaledLap_affine (R:=R) (μ:=μ) (F:=F) dρ nr Hreg (-1/R^2) 1
      change scaledLap R μ F z q=(-1/R^2)*scaledLap R μ F U q at E
      rw [E];unfold scaledLap;rw [lap_eq_drift dρ nr,A]
      have id:(-1/R^2)*(R^2*((areaScale F q)⁻¹*drift μ (orbitRadius F) U q))=
          -(drift μ (orbitRadius F) U q/areaScale F q):=by field_simp [R0.ne']
      rw [id];linarith only [Hlap]
    have nz:scaledNorm R μ F z q≤(2*(r/R))^2:=by
      have E:=scaledNorm_affine (R:=R) (μ:=μ) (F:=F) (Hreg.differentiableAt (by norm_num)) (-1/R^2) 1
      change scaledNorm R μ F z q=(-1/R^2)^2*scaledNorm R μ F U q at E
      rw [E];unfold scaledNorm gradSq;rw [A]
      have H:=mul_le_mul_of_nonneg_left Hgrad (inv_nonneg.mpr (sq_nonneg R))
      rw [Uval] at H
      field_simp [R0.ne'] at H ⊢
      simp only [div_eq_mul_inv] at H ⊢
      nlinarith only [H]
    have le:y q/2≤scaledLap R μ F (fun w=>(eta w)^2) q/2:=by
      have H:=mul_le_mul_of_nonneg_left (normalizedTwist_square_source Oo S hΛ qint c₀) (sq_nonneg R)
      unfold y bernsteinY eta scaledLap;nlinarith only [H]
    have ze:z q=1-(r/R)^2:=by unfold z;rw [Uval];ring
    have rr0:0≤r/R:=div_nonneg r0 R0.le
    have rr1:r/R≤1:=(div_le_iff₀ R0).2 (by simpa using rR)
    have sm:=small q qint rR
    have positive:=bernstein_positive_lap dρ nr xs ys zs etas rr0 rr1 u0 H0 n0 xe sm.1 yq sm.2 ze lx ly nx ny lz nz le
    exact bernstein_interior_no_max dρ nr xs ys zs etas positive testMax
  have atP:= (Mx p pD (by rw [zero];exact R0.le)).trans goalG
  have formula:G p=(3/2+x p)*y p+B p:=by unfold G E;rw [zero];field_simp [R0.ne'];ring
  rw [formula] at atP
  have B0:0≤B p:=by unfold B;positivity
  change y p≤46*K^2
  nlinarith only [atP,B0,mul_nonneg (x0 p) (y0 p)]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
