module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionMetric
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # The marked boundary of the actual orbit isometry
The positive smooth conformal factors on the compact rectangles
give uniform first derivative bounds, hence a continuous extension.
The lapse and axial radius distinguish the horizon and axis edges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}(I:Between S T)

theorem closed_rect_compact:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc

theorem exterior_closure:closure Exterior=closedOrbitRect2:=by
  rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  rfl

theorem exterior_subset_closed:Exterior⊆closedOrbitRect2:=
  fun _ h=>⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

private theorem abs_le_of_sq_le {x B:ℝ}(hB:0≤B)(h:x^2≤B):|x|≤B+1:=by
  rw [←sq_abs x] at h
  by_contra! e
  nlinarith [sq_nonneg (|x|-1),abs_nonneg x]

theorem derivative_bound:
    ∃K:ℝ,0<K∧∀ p∈Exterior,
      |dxConformal (component I 2) p|≤K ∧ |dyConformal (component I 2) p|≤K ∧
      |dxConformal (component I 3) p|≤K ∧ |dyConformal (component I 3) p|≤K:=by
  have ne:closedOrbitRect2.Nonempty:=⟨(0,0),⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩⟩
  obtain ⟨p,hp,hmax⟩:=closed_rect_compact.exists_isMaxOn ne S.a_smooth.continuous.continuousOn
  obtain ⟨q,hq,hmin⟩:=closed_rect_compact.exists_isMinOn ne T.a_smooth.continuous.continuousOn
  let D:=Real.exp (2*S.a p-2*T.a q)
  let B:=D*(1+S.μ^2)
  let K:=B+B/T.μ^2+1
  have dp:0<D:=Real.exp_pos _
  have bp:0<B:=mul_pos dp (by positivity)
  have kp:0<K:=by positivity
  refine ⟨K+1,by positivity,?_⟩
  intro z hz
  obtain ⟨_,_,_,_,_,_,_,ex,ey,_⟩:=metric_data I z hz
  let A:=Real.exp (2*T.a (orbitMap I z))
  let C:=Real.exp (2*S.a z)
  let fx:=dxConformal (component I 2) z
  let fy:=dyConformal (component I 2) z
  let gx:=dxConformal (component I 3) z
  let gy:=dyConformal (component I 3) z
  have ap:0<A:=Real.exp_pos _
  have e:C≤A*D:=by
    unfold C A D
    rw [←Real.exp_add,Real.exp_le_exp]
    have h1:S.a z≤S.a p:=hmax (exterior_subset_closed hz)
    have h2:T.a q≤T.a (orbitMap I z):=hmin (exterior_subset_closed (orbit_maps I hz))
    linarith
  have x:T.μ^2*fx^2+gx^2≤B:=by
    change A*(T.μ^2*fx^2+gx^2)=C*S.μ^2 at ex
    apply (le_of_mul_le_mul_left _ ap)
    rw [ex]
    calc
      C*S.μ^2≤(A*D)*S.μ^2:=mul_le_mul_of_nonneg_right e (sq_nonneg _)
      _≤A*B:=by unfold B; nlinarith [mul_nonneg ap.le dp.le]
  have y:T.μ^2*fy^2+gy^2≤B:=by
    change A*(T.μ^2*fy^2+gy^2)=C at ey
    apply (le_of_mul_le_mul_left _ ap)
    rw [ey]
    calc
      C≤A*D:=e
      _≤A*B:=by unfold B; nlinarith [mul_nonneg (mul_nonneg ap.le dp.le) (sq_nonneg S.μ)]
  have m:0<T.μ^2:=sq_pos_of_pos T.μ_pos
  have f(z':ℝ)(h:T.μ^2*z'^2≤B):z'^2≤K:=by
    have e':z'^2≤B/T.μ^2:=(le_div_iff₀ m).2 (by simpa [mul_comm] using h)
    unfold K;linarith
  have gx':gx^2≤K:=by
    unfold K
    linarith [mul_nonneg m.le (sq_nonneg fx),div_nonneg bp.le m.le]
  have gy':gy^2≤K:=by
    unfold K
    linarith [mul_nonneg m.le (sq_nonneg fy),div_nonneg bp.le m.le]
  exact ⟨abs_le_of_sq_le kp.le (f fx (by linarith [sq_nonneg gx])),
    abs_le_of_sq_le kp.le (f fy (by linarith [sq_nonneg gy])),
    abs_le_of_sq_le kp.le gx',abs_le_of_sq_le kp.le gy'⟩

private theorem derivative_components (f:OrbitPlane→ℝ)(p v:OrbitPlane):
    fderiv ℝ f p v=v.1*dxConformal f p+v.2*dyConformal f p:=by
  have e:v=v.1 • (1,0)+v.2 • (0,1):=by ext <;> simp
  conv_lhs=>rw [e]
  rw [map_add,map_smul,map_smul]
  rfl

theorem component_lipschitz(i:Fin 4)(hi:i=2∨i=3):
    ∃K:ℝ≥0,LipschitzOnWith K (component I i) Exterior:=by
  obtain ⟨M,hM,hb⟩:=derivative_bound I
  let K:ℝ≥0:=⟨2*M,by positivity⟩
  refine ⟨K,Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) ?_ ?_ ((convex_Ioo _ _).prod (convex_Ioo _ _))⟩
  · intro p hp
    exact ((comp_smooth I i).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt (by simp)
  · intro p hp
    obtain ⟨x2,y2,x3,y3⟩:=hb p hp
    have bx:|dxConformal (component I i) p|≤M:=by rcases hi with rfl|rfl <;> assumption
    have by':|dyConformal (component I i) p|≤M:=by rcases hi with rfl|rfl <;> assumption
    change ‖fderiv ℝ (component I i) p‖≤2*M
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [derivative_components]
    calc
      ‖v.1*dxConformal (component I i) p+v.2*dyConformal (component I i) p‖
          ≤ ‖v.1*dxConformal (component I i) p‖+‖v.2*dyConformal (component I i) p‖:=norm_add_le _ _
      _=|v.1| * |dxConformal (component I i) p| + |v.2| * |dyConformal (component I i) p|:=by
        simp [Real.norm_eq_abs,abs_mul]
      _≤‖v‖*M+‖v‖*M:=by
        have bv1:|v.1|≤‖v‖:=by rw [Prod.norm_def];exact le_max_left _ _
        have bv2:|v.2|≤‖v‖:=by rw [Prod.norm_def];exact le_max_right _ _
        exact add_le_add (mul_le_mul bv1 bx (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul bv2 by' (abs_nonneg _) (norm_nonneg _))
      _=2*M*‖v‖:=by ring

structure Extension where
  F:OrbitPlane→OrbitPlane
  cont:Continuous F
  eq:EqOn F (orbitMap I) Exterior

theorem extension_exists:Nonempty (Extension I):=by
  obtain ⟨K,h⟩:=component_lipschitz I 2 (Or.inl rfl)
  obtain ⟨f,hf,ef⟩:=h.extend_real
  obtain ⟨L,k⟩:=component_lipschitz I 3 (Or.inr rfl)
  obtain ⟨g,hg,eg⟩:=k.extend_real
  exact ⟨⟨fun p=>(f p,g p),hf.continuous.prodMk hg.continuous,fun p hp=>Prod.ext (ef hp).symm (eg hp).symm⟩⟩

namespace Extension
variable (E:Extension I)

theorem maps:MapsTo E.F closedOrbitRect2 closedOrbitRect2:=by
  have h:MapsTo E.F Exterior Exterior:=fun p hp=>E.eq hp ▸ orbit_maps I hp
  simpa only [exterior_closure] using h.closure E.cont

theorem surj:SurjOn E.F closedOrbitRect2 closedOrbitRect2:=by
  have im:Exterior⊆E.F '' closedOrbitRect2:=by
    intro p hp
    obtain ⟨z,hz,e⟩:=orbit_surj I hp
    exact ⟨z,exterior_subset_closed hz,(E.eq hz).trans e⟩
  have c:closure Exterior⊆E.F '' closedOrbitRect2:=
    closure_minimal im (closed_rect_compact.image E.cont).isClosed
  rwa [exterior_closure] at c

theorem V_eq:EqOn (T.V∘E.F) S.V closedOrbitRect2:=by
  apply (show EqOn (T.V∘E.F) S.V Exterior from fun p hp=>by
    change T.V (E.F p)=S.V p
    rw [E.eq hp]
    exact (metric_data I p hp).1).of_subset_closure
  · exact ((V_smooth T).continuous.comp E.cont).continuousOn
  · exact (V_smooth S).continuous.continuousOn
  · exact exterior_subset_closed
  · exact exterior_closure.symm ▸ Subset.rfl

theorem U_eq:EqOn (fun p=>I.s*T.U (E.F p)) S.U closedOrbitRect2:=by
  apply (show EqOn (fun p=>I.s*T.U (E.F p)) S.U Exterior from fun p hp=>by
    change I.s*T.U (E.F p)=S.U p
    rw [E.eq hp]
    exact (metric_data I p hp).2.1).of_subset_closure
  · exact (continuous_const.mul ((U_smooth T).continuous.comp E.cont)).continuousOn
  · exact (U_smooth S).continuous.continuousOn
  · exact exterior_subset_closed
  · exact exterior_closure.symm ▸ Subset.rfl

theorem U_zero_iff (R:Space)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    R.U p=0↔p.1=0∨p.1=Real.pi:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  constructor
  · intro h
    rcases mul_eq_zero.mp h with a|a
    · by_contra! n
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hp.1.1 n.1.symm)
        (lt_of_le_of_ne hp.1.2 n.2)).ne' a
    · exact False.elim ((R.quotient_pos p hp).1.ne' a)
  · rintro (a|a) <;> rw [a] <;> simp

theorem V_zero_iff (R:Space)(p:OrbitPlane)(hp:p∈closedOrbitRect2):
    R.V p=0↔p.2=0∨p.2=Real.pi:=by
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  constructor
  · intro h
    rcases mul_eq_zero.mp h with a|a
    · by_contra! n
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hp.2.1 n.1.symm)
        (lt_of_le_of_ne hp.2.2 n.2)).ne' a
    · exact False.elim ((R.quotient_pos p hp).2.ne' a)
  · rintro (a|a) <;> rw [a] <;> simp

theorem horizon_boundary (p:OrbitPlane)(hp:p∈closedOrbitRect2):
    ((E.F p).1=0∨(E.F p).1=Real.pi)↔(p.1=0∨p.1=Real.pi):=by
  rw [←U_zero_iff T _ (maps I E hp),←U_zero_iff S _ hp]
  have e:I.s*T.U (E.F p)=S.U p:=U_eq I E hp
  rw [←e]
  exact ⟨fun h=>by rw [h,mul_zero],fun h=>(mul_eq_zero.mp h).resolve_left I.s_pos.ne'⟩

theorem axis_boundary (p:OrbitPlane)(hp:p∈closedOrbitRect2):
    ((E.F p).2=0∨(E.F p).2=Real.pi)↔(p.2=0∨p.2=Real.pi):=by
  rw [←V_zero_iff T _ (maps I E hp),←V_zero_iff S _ hp]
  have e:T.V (E.F p)=S.V p:=V_eq I E hp
  rw [e]

end Extension
end TruthMines.Results.KerrDeSitterUniqueness.Transition
