module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointSupportInward
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RegularBallMinimizer
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CenterDistanceSupport
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.InteriorComparison
import Mathlib.Tactic

/-! # Global Cheng--Yau energy bound on the full orbit rectangle.

The ball is in the genuine compact completion, not a coordinate disk.
At a regular boundary maximum the minimizing segment reaches the horizon
transversally, and the one-sided upper support excludes that maximum.
The cut locus is handled by the actual endpoint variation. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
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

theorem horizon_excludes_cutoff_plus_max {μ:ℝ}(hm:μ≠0){F:Fields}{q:ℝ→Plane}{J:Set ℝ}{E B:Plane→ℝ}
    (Jo:IsOpen J){r R:ℝ}(hr:0<r)(R0:0<R)(rR:r<R)(inc:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t)
    (hk:ContDiffOn ℝ ∞ F.k Bπ)
    (Ereg:ContDiffOn ℝ ∞ E Bπ)
    (hF:ContinuousOn (completionDensity F) Dπ)
    (height:∀t∈Icc 0 r,(q t).2∈Ioo 0 Real.pi)
    {edge far sgn:ℝ}(sgn0:sgn≠0)(touch:(q r).1=edge)
    (near:∀t∈Ico 0 r,0<sgn*((q t).1-edge))
    (opp:∀t∈Icc 0 r,sgn*((q t).1-far)<0)
    (valid:∀z:Plane,0<sgn*(z.1-edge)→sgn*(z.1-far)<0→z.2∈Ioo 0 Real.pi→z∈Dπ∧0<F.axial z)
    (out:sgn*(deriv q r).1<0)
    (even:directional (sgn,0) E (q r)=0)
    (E0:0<E (q r))
    (Breg:ContDiffOn ℝ ∞ B Bπ)(Beven:directional (sgn,0) B (q r)=0)
    (max:∀z∈Dπ,finiteAreaDistance μ F Dπ (q 0) z≤R→
      E z*(R^2-(finiteAreaDistance μ F Dπ (q 0) z)^2)^2+B z≤E (q r)*(R^2-r^2)^2+B (q r)):
    False := by
  have Bo:IsOpen Bπ:=isOpen_univ.prod isOpen_Ioo
  have img:MapsTo q (Icc 0 r) Bπ:=fun t ht=>⟨mem_univ _,height t ht⟩
  obtain ⟨UV,upper⟩:=endpoint_support_inward hm Jo hr inc qs (qs.deriv_of_isOpen Jo (by simp))
    unit (fun t ht=>rfl) hF sgn0 touch near opp height valid
  obtain ⟨us,d1,d2,-,-⟩:=endpoint_support_trace hm Bo hk Jo hr inc qs img unit acc
  have dir:=endpoint_support_direction hm (unit r ⟨hr.le,le_rfl⟩) d1 d2 (sgn,0)
  have s:0<areaScale F (q r):=Real.exp_pos _
  have inward:directional (sgn,0) (endpointEnergySupport μ F q (deriv q) r) (q r)<0:=by
    rw [dir]
    unfold areaMetric
    simp only [mul_zero,add_zero]
    rw [show μ^2*(deriv q r).1*sgn=μ^2*(sgn*(deriv q r).1) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg s (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hm) out))
  exact cutoff_plus_no_horizon_max hr.le R0 rR UV E0
    ((Ereg.contDiffAt (Bo.mem_nhds (img ⟨hr.le,le_rfl⟩))).of_le (by simp))
    (us.of_le (by simp)) even inward
    ((Breg.contDiffAt (Bo.mem_nhds (img ⟨hr.le,le_rfl⟩))).of_le (by simp)) Beven
    (fun _ _=>ENNReal.toReal_nonneg) upper max



/-- At a positive cutoff maximum with a horizontally even additive term, the
actual compact completion provides a smooth upper distance support in the
physical interior. The horizon cannot be a strict-cutoff maximum. -/
theorem native_ball_support_at_cutoff_plus_max {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift E B:Plane→ℝ}
    {μ Λ C R:ℝ}(hm:0<μ)(hΛ:0≤Λ)(C0:0<C)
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
    (Ereg:ContDiffOn ℝ ∞ E Bπ)
    (Eleft:∀x y:ℝ,y∈Ioo 0 Real.pi→E (2*0-x,y)=E (x,y))
    (Eright:∀x y:ℝ,y∈Ioo 0 Real.pi→E (2*Real.pi-x,y)=E (x,y))
    (Breg:ContDiffOn ℝ ∞ B Bπ)
    (Bleft:∀x y:ℝ,y∈Ioo 0 Real.pi→B (2*0-x,y)=B (x,y))
    (Bright:∀x y:ℝ,y∈Ioo 0 Real.pi→B (2*Real.pi-x,y)=B (x,y))
    {p z:Plane}(hp:p∈Ωπ)(zD:z∈Dπ)(R0:0<R)(Rd:R<nearestRodDistance μ F p)
    (rR':finiteAreaDistance μ F Dπ p z<R)(E0:0<E z)
    (Mx:∀w∈Dπ,finiteAreaDistance μ F Dπ p w≤R→
      E w*(R^2-(finiteAreaDistance μ F Dπ p w)^2)^2+B w≤
      E z*(R^2-(finiteAreaDistance μ F Dπ p z)^2)^2+B z):
    ∃U:Plane→ℝ,z∈Ωπ∧U z=(finiteAreaDistance μ F Dπ p z)^2∧ContDiffAt ℝ 2 U z∧
      (∀ᶠ w in 𝓝 z,(finiteAreaDistance μ F Dπ p w)^2≤U w)∧
      drift μ (orbitRadius F) U z/areaScale F z≤6∧
      conformalDot μ U U z/areaScale F z≤4*U z:=by
  let dist:=finiteAreaDistance μ F Dπ p
  let r:=dist z
  have r0:0≤r:=ENNReal.toReal_nonneg
  have rR:r<R:=rR'
  have hF:=cont.continuousOn (s:=Dπ)
  have Oo:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
  have Bo:IsOpen Bπ:=isOpen_univ.prod isOpen_Ioo
  have OD:Ωπ⊆Dπ:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have OB:Ωπ⊆Bπ:=fun z hz=>⟨mem_univ _,hz.2⟩
  have pD:p∈Dπ:=OD hp
  change ∃U:Plane→ℝ,z∈Ωπ∧U z=r^2∧ContDiffAt ℝ 2 U z∧
    (∀ᶠ w in 𝓝 z,(dist w)^2≤U w)∧
    drift μ (orbitRadius F) U z/areaScale F z≤6∧conformalDot μ U U z/areaScale F z≤4*U z
  rcases eq_or_lt_of_le r0 with rz|rp
  · have eq:p=z:=rod_distance_separates_regular hm C0 cont density pD zD hp.2 rz.symm
    obtain ⟨U,V,Us,Up,UΔ,Ud⟩:=center_weighted_distance_support hm.ne' Oo OD (fun w hw=>(S.positive _ hw).2)
      hF hp (kreg.contDiffAt (Bo.mem_nhds (OB hp))).continuousAt
    rw [←eq,←rz,zero_pow (by norm_num)]
    exact ⟨U,hp,V,Us,Up,UΔ,Ud⟩
  · obtain ⟨q,J,Jo,inc,qs,q0,qr,img,y,inter,geo,unit,acc⟩:=
      regular_ball_minimizer hm C0 cont density kreg pos edge0 edgeπ left right hp zD rp (rR.trans Rd)
    have qR:q r=z:=qr
    have ep':r∈Icc 0 r:=⟨rp.le,le_rfl⟩
    have posQ:0<E (q r):=by rw [qR];exact E0
    have qmax:∀w∈Dπ,finiteAreaDistance μ F Dπ (q 0) w≤R→
        E w*(R^2-(finiteAreaDistance μ F Dπ (q 0) w)^2)^2+B w≤E (q r)*(R^2-r^2)^2+B (q r):=by
      rw [q0,qR];exact Mx
    have xint:z.1∈Ioo 0 Real.pi:=by
      constructor
      · by_contra! h
        have touch:(q r).1=0:=by rw [qR];exact le_antisymm h zD.1.1
        have out: (deriv q r).1<0:=(reflected_horizon_terminal_nonzero kreg left Jo rp inc qs acc (y _ ep') touch).1
          (fun t ht=>(inter ht).1.1)
        have en:directional (1,0) E (q r)=0:=by
          have ee:orbitD 0 E (q r)=0:=by
            have P:q r=(0,(q r).2):=Prod.ext touch rfl
            have H: DifferentiableAt ℝ E (q r):=(Ereg.contDiffAt (Bo.mem_nhds ⟨mem_univ _,y _ ep'⟩)).differentiableAt (by simp)
            rw [P] at H ⊢
            exact reflected_normal_derivative_zero H (Eventually.of_forall (fun x=>(Eleft x _ (y _ ep')).symm))
          exact ee
        have ben:directional (1,0) B (q r)=0:=by
          have ee:orbitD 0 B (q r)=0:=by
            have P:q r=(0,(q r).2):=Prod.ext touch rfl
            have H: DifferentiableAt ℝ B (q r):=(Breg.contDiffAt (Bo.mem_nhds ⟨mem_univ _,y _ ep'⟩)).differentiableAt (by simp)
            rw [P] at H ⊢
            exact reflected_normal_derivative_zero H (Eventually.of_forall (fun x=>(Bleft x _ (y _ ep')).symm))
          exact ee
        exact horizon_excludes_cutoff_plus_max hm.ne' Jo rp R0 rR inc qs unit acc kreg Ereg hF y
          (edge:=0) (far:=Real.pi) (sgn:=1) one_ne_zero touch
          (fun t ht=>by simpa using (inter ht).1.1)
          (fun t ht=>by
            rcases lt_or_eq_of_le ht.2 with a|a
            · simpa using sub_neg.mpr (inter ⟨ht.1,a⟩).1.2
            · rw [a,touch];simp [Real.pi_pos])
          (fun w L H Y=>by
            simp only [sub_zero,one_mul,sub_neg] at L H
            exact ⟨OD ⟨⟨L,H⟩,Y⟩,pos _ ⟨⟨L.le,H.le⟩,Y⟩⟩)
          (by simpa using out) en posQ Breg ben qmax
      · by_contra! h
        have touch:(q r).1=Real.pi:=by rw [qR];exact le_antisymm zD.1.2 h
        have out:0<(deriv q r).1:=(reflected_horizon_terminal_nonzero kreg right Jo rp inc qs acc (y _ ep') touch).2
          (fun t ht=>(inter ht).1.2)
        have en:directional (-1,0) E (q r)=0:=by
          have ee:orbitD 0 E (q r)=0:=by
            have P:q r=(Real.pi,(q r).2):=Prod.ext touch rfl
            have H: DifferentiableAt ℝ E (q r):=(Ereg.contDiffAt (Bo.mem_nhds ⟨mem_univ _,y _ ep'⟩)).differentiableAt (by simp)
            rw [P] at H ⊢
            exact reflected_normal_derivative_zero H (Eventually.of_forall (fun x=>(Eright x _ (y _ ep')).symm))
          rw [directional_components,ee];ring
        have ben:directional (-1,0) B (q r)=0:=by
          have ee:orbitD 0 B (q r)=0:=by
            have P:q r=(Real.pi,(q r).2):=Prod.ext touch rfl
            have H: DifferentiableAt ℝ B (q r):=(Breg.contDiffAt (Bo.mem_nhds ⟨mem_univ _,y _ ep'⟩)).differentiableAt (by simp)
            rw [P] at H ⊢
            exact reflected_normal_derivative_zero H (Eventually.of_forall (fun x=>(Bright x _ (y _ ep')).symm))
          rw [directional_components,ee];ring
        exact horizon_excludes_cutoff_plus_max hm.ne' Jo rp R0 rR inc qs unit acc kreg Ereg hF y
          (edge:=Real.pi) (far:=0) (sgn:=-1) (by norm_num) touch
          (fun t ht=>by simp;exact (inter ht).1.2)
          (fun t ht=>by
            rcases lt_or_eq_of_le ht.2 with a|a
            · simpa using (inter ⟨ht.1,a⟩).1.1
            · rw [a,touch];simp [Real.pi_pos])
          (fun w L H Y=>by
            simp only [neg_one_mul,neg_pos,neg_lt_zero,sub_zero,sub_neg] at L H
            exact ⟨OD ⟨⟨H,L⟩,Y⟩,pos _ ⟨⟨H.le,L.le⟩,Y⟩⟩)
          (by simpa using out) en posQ Breg ben qmax
    have qint:MapsTo q (Icc 0 r) Ωπ:=by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with h|h
      · exact inter ⟨ht.1,h⟩
      · rw [h,qR];exact ⟨xint,qr ▸ y _ ep'⟩
    have minim:finiteAreaDistance μ F Dπ (q 0) (q r)=r:=by rw [q0,qR]
    obtain ⟨value,us,upper,Δ,grad⟩:=native_weighted_endpoint_support hm hΛ rp Oo OD S shiftEq every hF
      (kreg.mono OB) Jo inc qs qint unit acc minim
    rw [q0,qR] at upper
    refine ⟨endpointEnergySupport μ F q (deriv q) r,⟨xint,qr ▸ y _ ep'⟩,?_,?_,upper,?_,?_⟩
    · rw [←qR];exact value
    · rw [←qR];exact us
    · rw [←qR];exact Δ
    · rw [←qR,grad,value]

theorem global_energy_distance_bound {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {μ Λ C:ℝ}(hm:0<μ)(hΛ:0≤Λ)(C0:0<C)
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
    (Ereg:ContDiffOn ℝ ∞ (energy μ F) Bπ)
    (Eleft:∀x y:ℝ,y∈Ioo 0 Real.pi→energy μ F (2*0-x,y)=energy μ F (x,y))
    (Eright:∀x y:ℝ,y∈Ioo 0 Real.pi→energy μ F (2*Real.pi-x,y)=energy μ F (x,y))
    (Vreg:ContDiffOn ℝ ∞ F.axial Ωπ)(Yreg:ContDiffOn ℝ ∞ F.twist Ωπ)
    {p:Plane}(hp:p∈Ωπ):
    (nearestRodDistance μ F p)^2*energy μ F p≤24 := by
  let d:=nearestRodDistance μ F p
  let dist:=finiteAreaDistance μ F Dπ p
  let e:=energy μ F
  change d^2*e p≤24
  have d0:0≤d:=le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  by_cases dz:d=0
  · rw [dz,zero_pow (by norm_num),zero_mul];norm_num
  have dp:0<d:=lt_of_le_of_ne d0 (Ne.symm dz)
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
  have energy_diff(z:Plane)(hz:z∈Ωπ):e z^2≤drift μ (orbitRadius F) e z/areaScale F z:=by
    obtain ⟨t,ht,⟨P⟩⟩:=every z hz
    have hV:ContDiffAt ℝ 3 F.axial (proj (c t)):=by rw [ht];exact (Vreg.contDiffAt (Oo.mem_nhds hz)).of_le (by simp)
    have hY:ContDiffAt ℝ 3 F.twist (proj (c t)):=by rw [ht];exact (Yreg.contDiffAt (Oo.mem_nhds hz)).of_le (by simp)
    have H:=energy_subsolution hm hΛ P S shiftEq hV hY
    rw [ht] at H;exact H
  have estimate(R:ℝ)(R0:0<R)(Rd:R<d):R^2*e p≤24:=by
    by_cases ep:0<e p
    · letI:CompactSpace Dπ:=isCompact_iff_compactSpace.mp cp
      let B:Set Dπ:={z|dist z.val≤R}
      have cd:Continuous (fun z:Dπ=>dist z.val):=dc.comp_continuous continuous_subtype_val (fun z=>z.property)
      have bc:IsCompact B:=(isClosed_le cd continuous_const).isCompact
      have pb:(⟨p,pD⟩:Dπ)∈B:=by change dist p≤R;rw [zero];exact R0.le
      have axisfree(z:Plane)(hz:z∈Dπ)(h:z.2∉Ioo 0 Real.pi)(cut:dist z≤R):False:=by
        have nr:0≤dist z:=ENNReal.toReal_nonneg
        rcases eq_or_lt_of_le nr with z0|r0
        · have eq:=rod_distance_separates_regular hm C0 cont density pD hz hp.2 z0.symm
          exact h (eq ▸ hp.2)
        · obtain ⟨q,J,Jopen,inc,qs,q0,qr,img,y,inter,geo,unit,acc⟩:=
            regular_ball_minimizer hm C0 cont density kreg pos edge0 edgeπ left right hp hz r0 (cut.trans_lt Rd)
          exact h (qr ▸ y _ ⟨r0.le,le_rfl⟩)
      have Bmap:MapsTo (fun z:Dπ=>z.val) B Bπ:=by
        intro z hz
        exact ⟨mem_univ _,by_contra fun h=>axisfree z.val z.property h hz⟩
      let G:=fun z:Dπ=>e z.val*(R^2-(dist z.val)^2)^2
      have Ec:ContinuousOn (fun z:Dπ=>e z.val) B:=Ereg.continuousOn.comp continuous_subtype_val.continuousOn Bmap
      have GC:ContinuousOn G B:=Ec.mul ((continuousOn_const.sub (cd.continuousOn.pow 2)).pow 2)
      obtain ⟨m,mb,mx⟩:=bc.exists_isMaxOn ⟨_,pb⟩ GC
      let z:=m.val
      let r:=dist z
      have zD:z∈Dπ:=m.property
      have zr:r≤R:=mb
      have r0:0≤r:=ENNReal.toReal_nonneg
      have mP:0<e z*(R^2-r^2)^2:=by
        apply lt_of_lt_of_le _ (mx pb)
        change 0<e p*(R^2-(dist p)^2)^2
        rw [zero,zero_pow (by norm_num),sub_zero]
        exact mul_pos ep (sq_pos_of_pos (sq_pos_of_pos R0))
      have er:0<e z:=pos_of_mul_pos_left mP (sq_nonneg _)
      have rR:r<R:=by
        rcases lt_or_eq_of_le zr with h|h
        · exact h
        · rw [h,sub_self,zero_pow (by norm_num),mul_zero] at mP;exact (lt_irrefl _ mP).elim
      have Mx(w:Plane)(hw:w∈Dπ)(wr:dist w≤R):e w*(R^2-(dist w)^2)^2≤e z*(R^2-r^2)^2:=
        mx (show (⟨w,hw⟩:Dπ)∈B from wr)
      have support:=native_ball_support_at_cutoff_plus_max (E:=e) (B:=fun _=>0) hm hΛ C0 S shiftEq every
        cont density kreg pos edge0 edgeπ left right Ereg Eleft Eright
        contDiffOn_const (fun _ _ _=>rfl) (fun _ _ _=>rfl) hp zD R0 Rd rR er
        (fun w hw dr=>by simpa only [add_zero,mul_comm (e w),mul_comm (e z)] using Mx w hw dr)
      obtain ⟨U,zint,V,Us,Up,UΔ,Ud⟩:=support
      have hs:U z<R^2:=by rw [V];nlinarith only [mul_pos (sub_pos.mpr rR) (add_pos_of_pos_of_nonneg R0 r0)]
      have Es:ContDiffAt ℝ 2 e z:=(Ereg.contDiffAt (Bo.mem_nhds (OB zint))).of_le (by simp)
      have evE:∀ᶠ w in 𝓝 z,0<e w:=Es.continuousAt.tendsto.eventually (Ioi_mem_nhds er)
      have evU:∀ᶠ w in 𝓝 z,U w<R^2:=Us.continuousAt.tendsto.eventually (Iio_mem_nhds hs)
      have Max:IsLocalMax (fun w=>(R^2-U w)^2*e w) z:=by
        filter_upwards [Up,evE,evU,Oo.mem_nhds zint] with w sup he hu hw
        have dr:dist w≤R:=by
          by_contra! bad
          have D0:0≤dist w:=ENNReal.toReal_nonneg
          nlinarith only [sup,hu,mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg R0 D0)]
        have sqle:(R^2-U w)^2≤(R^2-(dist w)^2)^2:=
          (sq_le_sq₀ (sub_pos.mpr hu).le (by linarith only [hu,sup])).2 (by linarith only [sup])
        rw [V,mul_comm _ (e z)]
        exact (mul_le_mul_of_nonneg_right sqle he.le).trans (by rw [mul_comm];exact Mx w (OD hw) dr)
      have H:=energy_at_contact R0 hs Us Es UΔ Ud (energy_diff z zint) Max
      rw [V] at H
      have HH:=Mx p pD (by rw [zero];exact R0.le)
      rw [zero] at HH
      have L:e p*R^4≤24*R^2:=by nlinarith only [HH,H]
      by_contra! b
      nlinarith only [L,mul_pos (sub_pos.mpr b) (sq_pos_of_pos R0)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) (le_of_not_gt ep)).trans (by norm_num)
  have lim: Tendsto (fun R:ℝ=>R^2*e p) (𝓝[<] d) (𝓝 (d^2*e p)):=
    (continuous_id.pow 2 |>.mul continuous_const).continuousAt.continuousWithinAt
  have b:∀ᶠ R in 𝓝[<] d,R^2*e p≤24:=by
    filter_upwards [(eventually_gt_nhds dp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with R hR hd
    exact estimate R hR hd
  exact le_of_tendsto lim b

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
