module

public import TruthMines.Results.ErgoregionNullLifetime.ShortLog
public import TruthMines.Results.KillingHorizonAccumulation.Statement
public import TruthMines.Results.StationaryNullConfinement.Riccati
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart

/-! Isolated transverse contact forces a single smooth sheet, including
membership of the original set without taking its closure. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

variable {X : Type*} [TopologicalSpace X] {x : X} {U : Set X}

/-- A zero on a transversal persists for all nearby starting points.
Only the sign change of the central germ is used. -/
private theorem crossing {γ : ℝ → X} {F : X × X → ℝ} {P : ℝ → Prop}
    (hu : U ∈ 𝓝 x)
    (cont : ∀ y ∈ U, ∀ z ∈ U, ContinuousAt F (y,z))
    (near : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt γ t ∧ γ t ∈ U ∧ F (x,γ t) = t ∧ P t) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∃ t : ℝ, γ t ∈ U ∧ F (y,γ t) = 0 ∧ P t := by
  obtain ⟨l,r,lr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨a,la,an⟩ := exists_between lr.1
  obtain ⟨b,bp,br⟩ := exists_between lr.2
  have ab := an.trans bp
  have good (t) (ht : t ∈ Icc a b) := sub (show t ∈ Ioo l r from
    ⟨la.trans_le ht.1,ht.2.trans_lt br⟩)
  obtain ⟨_,au,ea,_⟩ := good _ (left_mem_Icc.mpr ab.le)
  obtain ⟨_,bu,eb,_⟩ := good _ (right_mem_Icc.mpr ab.le)
  have ct (t : ℝ) (h : γ t ∈ U) : ContinuousAt (fun y => F (y,γ t)) x :=
    (cont _ (mem_of_mem_nhds hu) _ h).comp (f := fun y => (y,γ t))
      (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [hu,(ct a au).eventually (gt_mem_nhds (ea.trans_lt an)),
    (ct b bu).eventually (lt_mem_nhds (bp.trans_eq eb.symm))] with y hy ya yb
  have cf : ContinuousOn (fun t => F (y,γ t)) (Icc a b) := by
    intro t ht
    exact ((cont _ hy _ (good _ ht).2.1).comp (f := fun s => (y,γ s))
      (continuousAt_const.prodMk (good _ ht).1)).continuousWithinAt
  obtain ⟨s,st,z⟩ := intermediate_value_Icc ab.le cf (show (0 : ℝ) ∈ Icc _ _ from ⟨ya.le,yb.le⟩)
  exact ⟨hy,s,(good s st).2.1,z,(good s st).2.2.2⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M}
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

local notation "V" => TangentSpace I₀ p
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

theorem deriv_launch (D : Conn)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (v : V) {f : M → ℝ} (hf : ContMDiffAt I₀ Iᵣ ∞ f p) :
    HasDerivAt (f ∘ maximalGeodesic D hs (TotalSpace.mk' E p v)) (mfderiv I₀ Iᵣ f p v) 0 := by
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  have h0 := maximalGeodesic_initial D hs u
  have start : γ 0 = p := congrArg (fun z : TM => z.1) h0
  have hg := (maximalGeodesic_spec D hs u).1.1.contMDiffAt
    ((geodesicTimeDomain_open D hs u).mem_nhds (geodesicTimeDomain_zero D hs u))
  have d := chart_curve_hasDerivAt (f := f) (γ := γ) (start.symm ▸ hf) hg
  let eval := fun z : TM => mfderiv I₀ Iᵣ f z.1 z.2
  change HasDerivAt (f ∘ γ) (eval (tangentLift (E := E) γ 0)) 0 at d
  rw [h0] at d
  exact d

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem regular_near {f : M → ℝ} (hf : ContMDiffAt I₀ Iᵣ ∞ f p)
    (nz : mfderiv I₀ Iᵣ f p ≠ 0) :
    ∀ᶠ x in 𝓝 p, mfderiv I₀ Iᵣ f x ≠ 0 := by
  obtain ⟨v,nv⟩ : ∃ v, mfderiv I₀ Iᵣ f p v ≠ 0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext h)
  let u : TM := TotalSpace.mk' E p v
  have sm : ContMDiffAt (I₀).tangent (Iᵣ).tangent ∞ (tangentMap I₀ Iᵣ f) u :=
    hf.contMDiffAt_tangentMap (by simp)
  have ev := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ Iᵣ).continuous.continuousAt
    (x := tangentMap I₀ Iᵣ f u)
  have ct : ContinuousAt (fun z : TM => mfderiv I₀ Iᵣ f z.1 z.2) u :=
    ev.comp sm.continuousAt
  have sc : Tendsto (fun x => TotalSpace.mk' E x (extend E v x)) (𝓝 p) (𝓝 u) := by
    simpa only [u,extend_apply_self] using
      (contMDiffAt_extend (k := ∞) I₀ E v).continuousAt.tendsto
  have ne : ∀ᶠ x in 𝓝 p, mfderiv I₀ Iᵣ f x (extend E v x) ≠ 0 :=
    (ct.tendsto.comp sc).eventually (isOpen_ne.mem_nhds nv)
  filter_upwards [ne] with x nx e
  exact nx (by rw [e]; rfl)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem diagonal {F : M × M → ℝ}
    (sm : ContMDiffAt ((I₀).prod I₀) Iᵣ ∞ F (p,p))
    (zero : ∀ᶠ x in 𝓝 p, F (x,x) = 0)
    (v : V) :
    mfderiv I₀ Iᵣ (fun x => F (x,p)) p v + mfderiv I₀ Iᵣ (fun x => F (p,x)) p v = 0 := by
  have df := sm.mdifferentiableAt (by simp)
  have di : MDifferentiableAt I₀ I₀ id p := mdifferentiableAt_id
  have dc : MDifferentiableAt I₀ I₀ (fun _ : M => p) p := mdifferentiableAt_const
  have d1 := mfderiv_comp_apply (g := F) (f := fun x => (id x,p)) p df (di.prodMk dc) v
  have d2 := mfderiv_comp_apply (g := F) (f := fun x => (p,id x)) p df (dc.prodMk di) v
  have d := mfderiv_comp_apply (g := F) (f := fun x => (id x,id x)) p df (di.prodMk di) v
  have z : mfderiv I₀ Iᵣ (fun x => F (x,x)) p = 0 := by
    rw [Filter.EventuallyEq.mfderiv_eq (show (fun x => F (x,x)) =ᶠ[𝓝 p] fun _ => 0 from zero),
      mfderiv_const]
    ext
    simp
  rw [mfderiv_prodMk di dc] at d1
  rw [mfderiv_prodMk dc di] at d2
  rw [mfderiv_prodMk di di] at d
  simp only [Function.comp_def,id_eq,mfderiv_const,mfderiv_id] at d1 d2 d
  let A : V × V →L[ℝ] ℝ := mfderiv ((I₀).prod I₀) Iᵣ F (p,p)
  rw [d1,d2]
  change A (v,0) + A (0,v) = 0
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [z] at d
  exact d.symm

include met ht hT hk sat in
private theorem return_path {z : TM} {s : ℝ} (dt : s ∈ geodesicTimeDomain D hs z)
    (hz : G.form z.1 (T z.1) z.2 = 0) (hit : maximalGeodesic D hs z s ∈ S) :
    z.1 ∈ S := by
  let F := maximalGeodesicFlow D hs
  let w := orbit D hs z s
  have dn : -s ∈ geodesicTimeDomain D hs w :=
    (F.add_domain dt).mpr (by rw [add_neg_cancel]; exact F.zero_mem z)
  have rev : orbit D hs w (-s) = z := by
    change F.flow (-s) (F.flow s z) = z
    rw [← F.add_value dt dn,add_neg_cancel,F.initial]
  have mem : (orbit D hs w (-s)).1 ∈ S :=
    (sat w.1 hit).2 w.2 ((orbit_momentum met ht hT hk dt).trans hz) _ dn
  rwa [rev] at mem

/-- Singular/accumulating points of the given set, including any missing points. -/
def bad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (S : Set M) : Set M :=
  {p ∈ closure S | ¬ Single E S p}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem closed_bad : IsClosed (bad E S) := by
  apply isClosed_of_closure_subset
  intro q hq
  refine ⟨closure_minimal (show bad E S ⊆ closure S from fun _ h => h.1) isClosed_closure hq,?_⟩
  rintro ⟨_,f,sf,df,eq⟩
  obtain ⟨x,hx,sm,nz,nh⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually
    (eq.and ((regular_near sf df).and eq.eventually_nhds))).exists
  have xs : x ∈ S := by
    apply sm.2.mpr
    refine isClosed_singleton.mem_of_frequently_of_tendsto ?_ sm.1.continuousAt.tendsto
    exact ((mem_closure_iff_frequently.mp hx.1).and_eventually nh).mono fun _ h =>
      h.2.2.mp h.1
  exact hx.2 ⟨xs,f,sm.1,nz,nh⟩

include met ht hT hk sat in
theorem isolated_single (hp : p ∈ closure S) (v : V) (tv : G.form p (T p) v = 1)
    (iso : ∀ᶠ t in 𝓝 (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ S → t = 0) :
    Single E S p := by
  obtain ⟨U,hu,L,_,_,reach,diag,sm,rad⟩ := joint_short_logs g₀ D hs p
  let F := fun z : M × M => G.form z.1 (T z.1) (L z.1 z.2)
  let u := TotalSpace.mk' E p v
  let γ := maximalGeodesic D hs u
  have pu := mem_of_mem_nhds hu
  have h0 : γ 0 = p := congrArg (fun z : TM => z.1) (maximalGeodesic_initial D hs u)
  have ct : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt γ t := by
    have op := geodesicTimeDomain_open D hs u
    filter_upwards [op.eventually_mem (geodesicTimeDomain_zero D hs u)] with t ht
    exact (maximalGeodesic_spec D hs u).1.1.continuousOn.continuousAt (op.mem_nhds ht)
  have rg : ∀ᶠ t in 𝓝 (0 : ℝ), F (p,γ t) = t := by
    filter_upwards [rad v] with t ht
    change G.form p (T p) (L p (maximalGeodesic D hs u t)) = t
    rw [show L p (maximalGeodesic D hs u t) = t • v from ht,map_smul,smul_eq_mul,tv,mul_one]
  have hit : ∀ᶠ x in 𝓝 p, x ∈ U ∧ (x ∈ S → p ∈ S ∧ F (x,p) = 0) := by
    have tu : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      ct.self_of_nhds.eventually (show ∀ᶠ x in 𝓝 (γ 0), x ∈ U from h0.symm ▸ hu)
    have cross := crossing (γ := γ) (F := F) hu
      (fun x hx y hy => (sm T hT x hx y hy).continuousAt) (ct.and (tu.and (rg.and iso)))
    filter_upwards [cross] with x hx
    obtain ⟨xu,t,gt,z,i⟩ := hx
    refine ⟨xu,fun xs => ?_⟩
    obtain ⟨dt,h⟩ := reach x xu (γ t) gt
    have mem : γ t ∈ S := h ▸ (sat x xs).2 _ z 1 dt
    have e : γ t = p := by rw [i mem,h0]
    exact e ▸ And.intro mem z
  obtain ⟨_,qs,_,prop⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually hit).exists
  have ps := (prop qs).1
  have left (x) (hx : x ∈ U) : ContMDiffAt I₀ Iᵣ ∞ (fun y => F (y,p)) x :=
    (sm T hT x hx p pu).comp (f := fun y => (y,p)) x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨ps,fun y => F (y,p),left _ pu,?_,?_⟩
  · have right : ContMDiffAt I₀ Iᵣ ∞ (fun y => F (p,y)) p :=
      (sm T hT p pu p pu).comp (f := fun y => (p,y)) p
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have d := deriv_launch D hs v right
    have one := d.unique ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq rg)
    have zz : ∀ᶠ x in 𝓝 p, F (x,x) = 0 := by
      filter_upwards [hu] with x hx
      change G.form x (T x) (L x x) = 0
      rw [diag x hx,map_zero]
    have eq := diagonal (F := F) (sm T hT p pu p pu) zz v
    intro h
    rw [h,one,zero_apply,zero_add] at eq
    exact one_ne_zero (show (1 : ℝ) = 0 from eq)
  · filter_upwards [hit] with x hx
    refine ⟨left _ hx.1,fun m => (hx.2 m).2,fun hz => ?_⟩
    obtain ⟨dt,h⟩ := reach x hx.1 p pu
    exact return_path met ht hT hk sat dt hz (h.symm ▸ ps)

end TruthMines.Results.KillingHorizonAccumulation
