module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Conjugate
public import TruthMines.Results.KillingHorizonAccumulation.Contact
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Transport accumulating transversal hits by varying the initial phase of a
horizontal geodesic. The transverse Jacobi field is used only near launch. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
open TruthMines.Results.StationaryNullConfinement
namespace TruthMines.Results.KillingHorizonAccumulation

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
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
  (nt : ∀ x, T x ≠ 0)
  (sat : Saturated G.toPseudoRiemannianMetric D hs T S)

open Jacobi
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "V" => TangentSpace I₀ p

include sat hT in
theorem null_limit (hp : p ∈ closure S) : G.form p (T p) (T p) = 0 := by
  have cl : IsClosed {q | normT g₀ T q = 0} :=
    isClosed_eq (normT_continuous hT g₀) continuous_const
  exact closure_minimal (fun x h => (sat x h).1) cl hp

include met ht hT hk sat in
theorem transverse_hits (hp : p ∈ bad E S) (v : V) (tv : G.form p (T p) v = 1) :
    ∃ᶠ t in 𝓝[≠] (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ S := by
  rw [frequently_nhdsWithin_iff]
  intro h
  apply hp.2 (isolated_single met ht hT hk sat hp.1 v tv _)
  filter_upwards [h] with t ht mem
  exact not_ne_iff.mp fun n => ht ⟨mem,n⟩

include sat in
private theorem annihilate (hp : p ∈ S) {f : M → ℝ} (sm : ContMDiffAt I₀ Iᵣ ∞ f p)
    (eq : ∀ᶠ x in 𝓝 p, x ∈ S → f x = 0) (w : V) (orth : G.form p (T p) w = 0) :
    mfderiv I₀ Iᵣ f p w = 0 := by
  let z := TotalSpace.mk' E p w
  let γ := maximalGeodesic D hs z
  have op := geodesicTimeDomain_open D hs z
  have d0 := geodesicTimeDomain_zero D hs z
  have h0 : γ 0 = p := congrArg (fun a : TM => a.1) (maximalGeodesic_initial D hs z)
  have ct : Tendsto γ (𝓝 0) (𝓝 p) :=
    h0 ▸ (maximalGeodesic_spec D hs z).1.1.continuousOn.continuousAt (op.mem_nhds d0)
  have zero : ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ γ) t = 0 := by
    filter_upwards [ct.eventually eq,op.eventually_mem d0] with t ht dt
    exact ht ((sat p hp).2 w orth t dt)
  exact (deriv_launch D hs w sm).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq zero)

include sat in
theorem bad_of_hits {γ : ℝ → M} (sm : ContMDiffAt Iᵣ I₀ ∞ γ 0)
    (nz : G.form (γ 0) (T (γ 0)) (curveVelocity (I := I₀) γ 0) ≠ 0)
    (hit : ∃ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∈ S) :
    γ 0 ∈ bad E S := by
  have ct := sm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  refine ⟨isClosed_closure.mem_of_frequently_of_tendsto (hit.mono fun _ h => subset_closure h) ct,?_⟩
  rintro ⟨hp,f,sf,nf,eq⟩
  let v := curveVelocity (I := I₀) γ 0
  have zero : ∃ᶠ t in 𝓝[≠] (0 : ℝ), (f ∘ γ) t = 0 :=
    (hit.and_eventually (ct.eventually eq)).mono fun _ h => h.2.2.mp h.1
  have zv : mfderiv I₀ Iᵣ f (γ 0) v = 0 :=
    (chart_curve_hasDerivAt sf sm).deriv.symm.trans (deriv_zero_of_frequently_const zero)
  apply nf
  ext w
  let a := G.form (γ 0) (T (γ 0)) w / G.form (γ 0) (T (γ 0)) v
  have h : G.form (γ 0) (T (γ 0)) (w - a • v) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have test := annihilate sat hp sf (eq.mono fun _ h => h.2.mp) _ h
  rw [map_sub,map_smul,zv,smul_zero,sub_zero] at test
  exact test

include hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem horizontal (w v : V) (tw : G.form p (T p) w = 1)
    (tv : G.form p (T p) v = 0) :
    ∃ Y : Field, Y p = v ∧ (∀ q, G.form q (T q) (Y q) = 0) ∧
      ContMDiffAt I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) p := by
  let f := fun (u : V) (q : M) => G.form q (T q) (extend E u q)
  have sf (u : V) : ContMDiffAt I₀ Iᵣ ∞ (f u) p := by
    have h : ContMDiffAt I₀ ((I₀).prod Iᵣ) ∞ (fun q =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (f u q)) p :=
      (G.smooth_form p).clm_bundle_apply₂ (hT _) (contMDiffAt_extend I₀ E u)
    exact (Bundle.contMDiffAt_section p).mp h
  refine ⟨fun q => f w q • extend E v q - f v q • extend E w q,?_,?_,?_⟩
  · simp only [f,extend_apply_self,tw,tv,one_smul,zero_smul,sub_zero]
  · intro q
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)
  · exact ((sf w).smul_section (contMDiffAt_extend I₀ E v)).sub_section
      ((sf v).smul_section (contMDiffAt_extend I₀ E w))

private theorem variation_at (D : Conn)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (β : ℝ → TM) (sb : ContMDiffAt Iᵣ I₁ ∞ β 0)
    {t : ℝ} (dt : t ∈ geodesicTimeDomain D hs (β 0)) :
    ContMDiffAt I₂ I₀ ∞ (phaseVariation D hs β) (t,0) := by
  let F := maximalGeodesicFlow D hs
  have l : ContMDiffAt I₂ Iᵣ ∞ Prod.fst (t,(0 : ℝ)) := contDiffAt_fst.contMDiffAt
  have r : ContMDiffAt I₂ Iᵣ ∞ Prod.snd (t,(0 : ℝ)) := contDiffAt_snd.contMDiffAt
  have h := l.prodMk (sb.comp (f := Prod.snd) (t,0) r)
  exact tangent_proj_smooth.contMDiffAt.comp (t,0)
    ((F.smooth.contMDiffAt (F.open_domain.mem_nhds dt)).comp (t,0) h)

include met ht hT hk nt sat in
private theorem short_transport (hp : p ∈ bad E S) (v : V) (tv : G.form p (T p) v = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) t ∈ bad E S := by
  obtain ⟨w,_,tw⟩ := dual_timelike G (nt p) (null_limit hT sat hp.1)
  obtain ⟨Y,yp,ty,sy⟩ := horizontal hT w v tw tv
  let u := TotalSpace.mk' E p w
  let γ := maximalGeodesic D hs u
  let β := fun s => TotalSpace.mk' E (γ s) (Y (γ s))
  let α := phaseVariation D hs β
  have start : γ 0 = p := congrArg (fun a : TM => a.1) (maximalGeodesic_initial D hs u)
  have init : β 0 = TotalSpace.mk' E p v := by unfold β; rw [start,yp]
  have sb : ContMDiffAt Iᵣ I₁ ∞ β 0 := by
    have sm := (maximalGeodesic_spec D hs u).1.1.contMDiffAt
      ((geodesicTimeDomain_open D hs u).mem_nhds (geodesicTimeDomain_zero D hs u))
    rw [modelWithCornersSelf_prod]
    exact (show ContMDiffAt I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) (γ 0)
      from start.symm ▸ sy).comp (f := γ) 0 sm
  have d0 := geodesicTimeDomain_zero D hs (β 0)
  have op := geodesicTimeDomain_open D hs (β 0)
  let z := fun t => TotalSpace.mk' E (centerCurve α t) (variationField (E := E) α t)
  have eq (t) (dt : t ∈ geodesicTimeDomain D hs (β 0)) :
      z t = tangentLift (E := E) (fun s => α (t,s)) 0 := by
    have h : variationField (E := E) α t = curveVelocity (I := I₀) (fun s => α (t,s)) 0 :=
      variationField_slice α t (variation_at D hs β sb dt)
    unfold z
    rw [h]
    rfl
  have z0 : z 0 = u := by
    have line : (fun s => α (0,s)) = γ := by
      funext s
      exact (congrArg (fun a : TM => a.1) (orbit_zero D hs (β s)) : (orbit D hs (β s) 0).1 = (β s).1)
    rw [eq _ d0,line]
    exact maximalGeodesic_initial D hs u
  let m := fun a : TM => G.form a.1 (T a.1) a.2
  have cm : Continuous m :=
    G.toPseudoRiemannianMetric.continuous_pair (continuous_proj E _) (v := fun a : TM => T a.1)
      (w := fun a => a.2) (hT.continuous.comp (continuous_proj E _)) continuous_id
  have cz : ContinuousAt z 0 := (variationField_smoothAt α 0 (variation_at D hs β sb d0)).continuousAt
  have mn : m (z 0) ≠ 0 := by rw [z0]; exact tw.trans_ne one_ne_zero
  rw [← init]
  filter_upwards [op.eventually_mem d0,(cm.continuousAt.comp cz).eventually
    (isOpen_ne.mem_nhds mn)] with t dt nz
  have sm : ContMDiffAt Iᵣ I₀ ∞ (fun s => α (t,s)) 0 :=
    (variation_at D hs β sb dt).comp (f := fun s => (t,s)) 0
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  change m (z t) ≠ 0 at nz
  rw [eq t dt] at nz
  apply bad_of_hits sat sm nz
  let F := maximalGeodesicFlow D hs
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), t ∈ geodesicTimeDomain D hs (β s) :=
    (continuousAt_const.prodMk sb.continuousAt).preimage_mem_nhds (F.open_domain.mem_nhds dt)
  exact ((transverse_hits met ht hT hk sat hp w tw).and_eventually
    (near.filter_mono nhdsWithin_le_nhds)).mono fun s h =>
      (sat _ h.1).2 (Y (γ s)) (ty _) t h.2

include met ht hT hk nt sat in
/-- The whole singular locus is saturated. Continuation takes place on the
original maximal affine domain, including geodesics which return many times. -/
theorem bad_saturated : Saturated g₀ D hs T (bad E S) := by
  intro q hq
  refine ⟨null_limit hT sat hq.1,?_⟩
  intro v hv
  let u := TotalSpace.mk' E q v
  let I := geodesicTimeDomain D hs u
  let γ := maximalGeodesic D hs u
  let F := maximalGeodesicFlow D hs
  have op := geodesicTimeDomain_open D hs u
  have d0 := geodesicTimeDomain_zero D hs u
  let A := I ∩ γ ⁻¹' (bad E S)
  let C := I ∩ γ ⁻¹' (bad E S)ᶜ
  have oa : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨dt,ht'⟩
    let y := orbit D hs u t
    have ny := short_transport met ht hT hk nt sat (p := y.1) ht' y.2
      ((orbit_momentum met ht hT hk dt).trans hv)
    have sub : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
      have h : ContinuousAt (fun s => s - t) t := continuousAt_id.sub continuousAt_const
      simpa using h.tendsto
    filter_upwards [op.eventually_mem dt,sub.eventually ny] with s ds mem
    have d : (s - t,y) ∈ F.domain := (F.add_domain dt).mpr (by rw [show t + (s - t) = s by abel]; exact ds)
    have eq : γ s = maximalGeodesic D hs y (s-t) := by
      change (F.flow s u).1 = (F.flow (s-t) (F.flow t u)).1
      rw [← F.add_value dt d,show t + (s - t) = s by abel]
    exact ⟨ds,show γ s ∈ bad E S from eq.symm ▸ mem⟩
  have oc : IsOpen C :=
    (maximalGeodesic_spec D hs u).1.1.continuousOn.isOpen_inter_preimage op
      closed_bad.isOpen_compl
  have d : Disjoint A C := disjoint_left.mpr fun _ ha hc => hc.2 ha.2
  have cov : I ⊆ A ∪ C := fun x hx =>
    (em (γ x ∈ bad E S)).imp (fun a => ⟨hx,a⟩) (fun a => ⟨hx,a⟩)
  have zero : γ 0 = q := congrArg (fun a : TM => a.1) (orbit_zero D hs u)
  have init : (I ∩ A).Nonempty := ⟨0,d0,d0,show γ 0 ∈ bad E S from zero.symm ▸ hq⟩
  have all := (geodesicTimeDomain_interval D hs u).isPreconnected.subset_left_of_subset_union
    oa oc d cov init
  exact fun _ h => (all h).2

end TruthMines.Results.KillingHorizonAccumulation
