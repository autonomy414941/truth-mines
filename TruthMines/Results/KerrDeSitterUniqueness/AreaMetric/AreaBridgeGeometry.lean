module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.MinimalBridgeThrough
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedHorizonRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.VerticalHorizonLength
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # The actual minimizing bridge is a regular open meridian

The native signed-sine density calibrates the height even at the
collapsed axes. Thus the genuine distance geodesic through every
minimal-locus point lies at regular height internally. Reflection
excludes a horizon touch on a bridge shorter than either horizon.
The endpoints' longitudinal limits and smooth optical
reparametrization are handled separately. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem height_calibration {μ a b C:ℝ}{F:Fields}(ab:a≤b)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Icc a b×ˢIcc 0 Real.pi,Real.sin p.2≤C*|completionDensity F p|)
    {p q:Plane}(hp:p∈Icc a b×ˢIcc 0 Real.pi)(hq:q∈Icc a b×ˢIcc 0 Real.pi):
    |Real.cos q.2-Real.cos p.2|≤
      C*finiteAreaDistance μ F (Icc a b×ˢIcc 0 Real.pi) p q := by
  let D:=Icc a b×ˢIcc 0 Real.pi
  have Freg:ContinuousOn (completionDensity F) D:=cont.continuousOn
  obtain ⟨K,bnd⟩:=exists_areaDistance_bound (μ:=μ) ((convex_Icc a b).prod (convex_Icc 0 Real.pi))
    (isCompact_Icc.prod isCompact_Icc) Freg
  have fin:areaDistance μ F D p q≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bnd p hp q hq)
  apply areaDistance_test_bound Freg (u:=fun z:Plane=>Real.cos z.2)
    (fun z _=>Real.contDiff_cos.contDiffAt.comp z contDiffAt_snd) C0.le ?_ fin
  intro z hz v
  have hds:HasFDerivAt (fun z:Plane=>Real.cos z.2)
      ((-Real.sin z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z:=
    (Real.hasDerivAt_cos z.2).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [hds.fderiv]
  change |(-Real.sin z.2)*v.2|≤_
  rw [abs_mul,abs_neg,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2)]
  have R:|v.2|≤Real.sqrt ((μ*v.1)^2+v.2^2):=by
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have U:=mul_le_mul_of_nonneg_right (density z hz) (abs_nonneg v.2)
  have T:=mul_le_mul_of_nonneg_left R (mul_nonneg C0.le (abs_nonneg (completionDensity F z)))
  exact U.trans (by simpa only [areaSpeed,mul_assoc] using T)

theorem interior_minimal_bridge {μ a b C:ℝ}{F:Fields}(hm:0<μ)(ab:a<b)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Icc a b×ˢIcc 0 Real.pi,Real.sin p.2≤C*|completionDensity F p|)
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (pos:∀q∈Icc a b×ˢIoo 0 Real.pi,0<F.axial q)
    (edge0:∀q∈Icc a b×ˢ({0}:Set ℝ),F.axial q=0)
    (edgeπ:∀q∈Icc a b×ˢ({Real.pi}:Set ℝ),F.axial q=0)
    (left:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*a-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*b-x,y)=F.k (x,y))
    (l r:ℝ)(hl:l∈Icc a b)(hr:r∈Icc a b)
    (p:Icc a b×ˢIcc 0 Real.pi)
    (hp:p∈minimalLocus μ F (Icc a b×ˢIcc 0 Real.pi) (l,0) (r,Real.pi))
    (short:finiteAreaDistance μ F (Icc a b×ˢIcc 0 Real.pi) (l,0) (r,Real.pi)<
      min (∫y in (0:ℝ)..Real.pi,completionDensity F (a,y))
          (∫y in (0:ℝ)..Real.pi,completionDensity F (b,y))):
    let D:=Icc a b×ˢIcc 0 Real.pi
    let L:=finiteAreaDistance μ F D (l,0) (r,Real.pi)
    let tₚ:=finiteAreaDistance μ F D (l,0) p.val
    0<L∧∃γ:ℝ→Plane,γ tₚ=p.val∧MapsTo γ (Icc 0 L) D∧
      (γ 0).2=0∧(γ L).2=Real.pi∧ContinuousOn (fun t=>(γ t).2) (Icc 0 L)∧
      MapsTo γ (Ioo 0 L) (Ioo a b×ˢIoo 0 Real.pi)∧
      (∀s∈Icc 0 L,finiteAreaDistance μ F D (l,0) (γ s)=s∧
        finiteAreaDistance μ F D (γ s) (r,Real.pi)=L-s)∧
      (∀s∈Icc 0 L,∀t∈Icc 0 L,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)∧
      ∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t∧
        areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1∧
        HasDerivAt (deriv γ)
          (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
            (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
            (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t := by
  dsimp only
  let D:=Icc a b×ˢIcc 0 Real.pi
  let A:Plane:=(l,0)
  let B:Plane:=(r,Real.pi)
  let L:=finiteAreaDistance μ F D A B
  let I:=Ioo 0 L
  have hD:Convex ℝ D:=(convex_Icc a b).prod (convex_Icc 0 Real.pi)
  have hK:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have hF:ContinuousOn (completionDensity F) D:=cont.continuousOn
  have hA:A∈D:=⟨hl,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hB:B∈D:=⟨hr,⟨Real.pi_pos.le,le_rfl⟩⟩
  have cal:=height_calibration (μ:=μ) ab.le C0 cont density hA hB
  have P:2≤C*L:=by
    convert cal using 1 <;> norm_num [A,B]
  have L0:0<L:=by
    by_contra! no
    linarith only [P,mul_nonpos_of_nonneg_of_nonpos C0.le no]
  refine ⟨L0,?_⟩
  obtain ⟨g,gp,gd,gi⟩:=minimizing_geodesic_through (μ:=μ)
    hD hK hF ⟨A,hA⟩ ⟨B,hB⟩ p hp
  let γ:ℝ→Plane:=fun t=>(g t).val
  have img:∀t:ℝ,γ t∈D:=fun t=>(g t).property
  have data(t:ℝ)(ht:t∈Icc 0 L):
      finiteAreaDistance μ F D A (γ t)=t∧finiteAreaDistance μ F D (γ t) B=L-t:=gd t ht
  have iso(s:ℝ)(hs:s∈Icc 0 L)(t:ℝ)(ht:t∈Icc 0 L):
      finiteAreaDistance μ F D (γ s) (γ t)=|s-t|:=gi s hs t ht
  let y:=fun t:ℝ=>(γ t).2
  have y0:y 0=0:=by
    have H:=height_calibration (μ:=μ) ab.le C0 cont density hA (img 0)
    rw [(data 0 ⟨le_rfl,L0.le⟩).1] at H
    simp only [A,Real.cos_zero,mul_zero,abs_nonpos_iff] at H
    have E:Real.cos (y 0)=Real.cos 0:=by rw [Real.cos_zero];exact sub_eq_zero.mp H
    exact Real.strictAntiOn_cos.injOn (img 0).2 ⟨le_rfl,Real.pi_pos.le⟩ E
  have yL:y L=Real.pi:=by
    have H:=height_calibration (μ:=μ) ab.le C0 cont density (img L) hB
    rw [(data L ⟨L0.le,le_rfl⟩).2,sub_self,mul_zero,abs_nonpos_iff] at H
    have E:Real.cos (y L)=Real.cos Real.pi:=by exact (sub_eq_zero.mp H).symm
    exact Real.strictAntiOn_cos.injOn (img L).2 ⟨Real.pi_pos.le,le_rfl⟩ E
  have lips:LipschitzOnWith ⟨C,C0.le⟩ (fun t=>Real.cos (y t)) (Icc 0 L):=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
      have U:=height_calibration (μ:=μ) ab.le C0 cont density (img t) (img s)
      rw [iso t ht s hs,abs_sub_comm t s] at U
      change |Real.cos (γ s).2-Real.cos (γ t).2|≤C*|s-t|
      exact U
  have yc:ContinuousOn y (Icc 0 L):=by
    refine (Real.continuous_arccos.comp_continuousOn lips.continuousOn).congr ?_
    intro t ht
    exact (Real.arccos_cos (img t).2.1 (img t).2.2).symm
  have yregular(t:ℝ)(ht:t∈I):y t∈Ioo 0 Real.pi:=by
    have ht':t∈Icc 0 L:=Ioo_subset_Icc_self ht
    constructor
    · by_contra! no
      have z:y t=0:=le_antisymm no (img t).2.1
      have vanish:∀q∈D∩{q:Plane|q.2=0},F.axial q=0:=fun q h=>edge0 q ⟨h.1.1,h.2⟩
      have qaxis:γ t∈D∩{q:Plane|q.2=0}:=⟨img t,z⟩
      have aaxis:A∈D∩{q:Plane|q.2=0}:=⟨hA,rfl⟩
      have Z:=axis_distanceTo_eq_point (μ:=μ) (F:=F) hD rfl vanish (γ t) aaxis
      have Z':=axis_distanceTo_eq_point (μ:=μ) (F:=F) hD rfl vanish (γ t) qaxis
      rw [Z',areaDistance_self (img t),areaDistance_symm] at Z
      have E:(areaDistance μ F D A (γ t)).toReal=0:=by rw [←Z];rfl
      change finiteAreaDistance μ F D A (γ t)=0 at E
      rw [(data t ht').1] at E
      exact ht.1.ne' E
    · by_contra! no
      have z:y t=Real.pi:=le_antisymm (img t).2.2 no
      have vanish:∀q∈D∩{q:Plane|q.2=Real.pi},F.axial q=0:=fun q h=>edgeπ q ⟨h.1.1,h.2⟩
      have qaxis:γ t∈D∩{q:Plane|q.2=Real.pi}:=⟨img t,z⟩
      have baxis:B∈D∩{q:Plane|q.2=Real.pi}:=⟨hB,rfl⟩
      have Z:=axis_distanceTo_eq_point (μ:=μ) (F:=F) hD rfl vanish (γ t) baxis
      have Z':=axis_distanceTo_eq_point (μ:=μ) (F:=F) hD rfl vanish (γ t) qaxis
      rw [Z',areaDistance_self (img t)] at Z
      have E:(areaDistance μ F D (γ t) B).toReal=0:=by rw [←Z];rfl
      change finiteAreaDistance μ F D (γ t) B=0 at E
      rw [(data t ht').2] at E
      linarith only [E,ht.2]
  have jet(t:ℝ)(ht:t∈I):ContDiffAt ℝ ∞ γ t∧
      areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
          (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t:=
    rectangular_regular_geodesic hm ab Real.pi_pos isOpen_Ioo hF kreg pos left right (fun t _=>img t) (fun s hs t ht=>iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht))
      ht (yregular t ht)
  have smooth:ContDiffOn ℝ ∞ γ I:=fun t ht=>(jet t ht).1.contDiffWithinAt
  have horizon(edge:ℝ)(mem:edge∈Icc a b)(all:∀t∈I,(γ t).1=edge):
      L=∫s in (0:ℝ)..Real.pi,completionDensity F (edge,s):=by
    let W:=fun s:ℝ=>completionDensity F (edge,s)
    have cw:Continuous W:=cont.comp (continuous_const.prodMk continuous_id)
    have w0(s:ℝ)(hs:s∈Icc 0 Real.pi):0≤W s:=by
      have cases:s=0∨s=Real.pi∨s∈Ioo 0 Real.pi:=by
        rcases eq_or_lt_of_le hs.1 with e|l
        · exact Or.inl e.symm
        rcases eq_or_lt_of_le hs.2 with e|r
        · exact Or.inr (Or.inl e)
        exact Or.inr (Or.inr ⟨l,r⟩)
      rcases cases with e|e|inr
      · rw [e]
        unfold W completionDensity
        rw [edge0 (edge,0) ⟨mem,mem_singleton _⟩,zero_mul]
      · rw [e]
        unfold W completionDensity
        rw [edgeπ (edge,Real.pi) ⟨mem,mem_singleton _⟩,zero_mul]
      · exact (mul_pos (pos _ ⟨mem,inr⟩) (Real.exp_pos _)).le
    have dy(t:ℝ)(ht:t∈I):DifferentiableAt ℝ y t:=
      ((jet t ht).1.differentiableAt (by simp)).snd
    have energy(t:ℝ)(ht:t∈I):W (y t)^2*(deriv y t)^2=1:=by
      have U:((deriv γ t).1)=0:=by
        have A:HasDerivAt (fun x:ℝ=>(γ x).1) ((deriv γ t).1) t:=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((jet t ht).1.differentiableAt (by simp)).hasDerivAt
        have E:(fun s:ℝ=>(γ s).1)=ᶠ[𝓝 t] fun _=>edge:=
          (show ∀ᶠ s in 𝓝 t,s∈I from isOpen_Ioo.mem_nhds ht).mono all
        exact A.unique ((hasDerivAt_const t edge).congr_of_eventuallyEq E)
      have Y:deriv y t=(deriv γ t).2:=by
        have D:HasDerivAt y ((deriv γ t).2) t:=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ((jet t ht).1.differentiableAt (by simp)).hasDerivAt
        exact D.deriv
      have hp:0<F.axial (γ t):=pos _ ⟨(img t).1,yregular t ht⟩
      have E:γ t=(edge,y t):=Prod.ext (all t ht) rfl
      have H:areaScale F (γ t)*(μ^2*(deriv γ t).1*(deriv γ t).1+(deriv γ t).2*(deriv γ t).2)=1:=
        (jet t ht).2.1
      rw [←completionDensity_sq F hp,U,E] at H
      rw [Y]
      simpa [W,pow_two] using H
    exact vertical_horizon_length L0 Real.pi_pos.le cw w0 yc y0 yL dy energy
  have inside(t:ℝ)(ht:t∈I):(γ t).1∈Ioo a b:=by
    have h:=(img t).1
    constructor
    · by_contra! no
      have touch:(γ t).1=a:=le_antisymm no h.1
      have all:=reflected_horizon_coordinate_rigid kreg left isOpen_Ioo (convex_Ioo 0 L).isPreconnected
        smooth yregular (fun s hs=>(jet s hs).2.2)
        (Or.inl (fun s hs=>(img s).1.1)) ht touch
      have eq:=horizon a ⟨le_rfl,ab.le⟩ all
      exact (short.trans_le (min_le_left _ _)).ne eq
    · by_contra! no
      have touch:(γ t).1=b:=le_antisymm h.2 no
      have all:=reflected_horizon_coordinate_rigid kreg right isOpen_Ioo (convex_Ioo 0 L).isPreconnected
        smooth yregular (fun s hs=>(jet s hs).2.2)
        (Or.inr (fun s hs=>(img s).1.2)) ht touch
      have eq:=horizon b ⟨ab.le,le_rfl⟩ all
      exact (short.trans_le (min_le_right _ _)).ne eq
  exact ⟨γ,congrArg Subtype.val gp,fun t _=>img t,y0,yL,yc,
    fun t ht=>⟨inside t ht,yregular t ht⟩,data,iso,jet⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
