module

public import TruthMines.Results.ErgoregionNullLifetime.Statement

/-! Close the set of normal phases, not a chosen normal field. Its fibres
can have many directions. No smooth structure on the closure is assumed. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {k : TangentSpace 𝓘(ℝ,E) p}

def normalPhases (N : Field) (S : Set M) : Set TM :=
  {z | z.1 ∈ S ∧ ∃ a : ℝ, z.2 = a • N z.1}

def Incident (N : Field) (S : Set M) (p : M) (k : TangentSpace I₀ p) : Prop :=
  TotalSpace.mk' E p k ∈ closure (normalPhases N S)

theorem closure_map_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V : Set Y} {x : X} {f : X → Y} (hx : x ∈ closure U)
    (hf : ContinuousAt f x) (h : ∀ᶠ y in 𝓝 x, y ∈ U → f y ∈ V) :
    f x ∈ closure V :=
  mem_closure_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.mp hx).and_eventually h).mono (fun _ hy => hy.2 hy.1)) hf

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem incident_original (N : Field) (hp : p ∈ S) : Incident N S p (N p) :=
  subset_closure (show TotalSpace.mk' E p (N p) ∈ normalPhases N S from
    ⟨hp,1,(one_smul ℝ _).symm⟩)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Incident.base (h : Incident N S p k) : p ∈ closure S :=
  closure_map_at (f := fun z : TM => z.1) h (continuous_proj E _).continuousAt
    (Eventually.of_forall fun _ hz => hz.1)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Incident.smul (h : Incident N S p k) (a : ℝ) : Incident N S p (a • k) := by
  let e := trivializationAt E (TangentSpace I₀) p
  let u := TotalSpace.mk' E p k
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) p
  have cp : Continuous (fun z : TM => z.1) := continuous_proj E _
  have cont : ContinuousAt (scaleVector a) u := by
    rw [continuousAt_totalSpace E]
    refine ⟨cp.continuousAt,?_⟩
    have h₁ : ContinuousAt (fun z : TM => (e z).2) u :=
      (e.continuousAt (e.mem_source.mpr pb)).snd
    apply ((continuousAt_const (y := a)).smul h₁).congr_of_eventuallyEq
    filter_upwards [cp.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds pb)] with z hz
    exact (e.linear ℝ hz).map_smul a z.2
  apply closure_map_at (f := scaleVector a) h cont
  filter_upwards with z hz
  obtain ⟨hx,r,hr⟩ := hz
  exact ⟨hx,a*r,by change a • z.2 = _; rw [hr,smul_smul]; rfl⟩

/- Normalize in just one bundle chart. Compactness of the model unit
sphere supplies a limiting nonzero normal at every added point. -/
omit [CompleteSpace E] [T2Space M] in
theorem exists_incident (nz : ∀ p ∈ S, N p ≠ 0) (hp : p ∈ closure S) :
    ∃ k : TangentSpace I₀ p, k ≠ 0 ∧ Incident N S p k := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) p
  have near : p ∈ closure (e.baseSet ∩ S) := by
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp hp).and_eventually
      (e.open_baseSet.eventually_mem pb)).mono (fun _ h => ⟨h.2,h.1⟩)
  let c := chartAt E p
  have pc : p ∈ c.source := mem_chart_source E _
  have h : p ∈ closure ((e.baseSet ∩ S) ∩ c.source) :=
    mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp near).and_eventually
      (c.open_source.eventually_mem pc))
  obtain ⟨z,hz,tz⟩ := mem_closure_iff_seq_limit.mp (mem_closure_image (c.continuousAt pc) h)
  let x := c.symm ∘ z
  have hx (n) : x n ∈ e.baseSet ∩ S := by
    obtain ⟨q,hq,he⟩ := hz n
    simpa only [x,Function.comp_apply,← he,c.left_inv hq.2] using hq.1
  have tx : Tendsto x atTop (𝓝 p) := by
    simpa only [c.left_inv pc] using (c.symm.continuousAt (c.map_source pc)).tendsto.comp tz
  let A := fun i => e.continuousLinearEquivAt ℝ (x i) (hx i).1
  let w := fun i => A i (N (x i))
  let v := fun i => ‖w i‖⁻¹ • w i
  have unit (i) : v i ∈ Metric.sphere (0 : E) 1 := by
    have neq : w i ≠ 0 := fun h => nz _ (hx i).2 ((A i).injective (h.trans (map_zero _).symm))
    simp [v,norm_smul,neq]
  obtain ⟨y,hy,φ,hφ,ty⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq unit
  let L := e.continuousLinearEquivAt ℝ p pb
  have ny : y ≠ 0 := fun h => by simp [h] at hy
  refine ⟨L.symm y,fun h => ny (L.symm.injective (h.trans (map_zero _).symm)),?_⟩
  let J := e.toOpenPartialHomeomorph
  have conv : Tendsto (fun n => (x (φ n),v (φ n))) atTop (𝓝 (p,y)) :=
    (tx.comp hφ.tendsto_atTop).prodMk_nhds ty
  have push := (J.symm.continuousAt (e.mem_target.mpr pb)).tendsto.comp conv
  rw [show J.symm (p,y) = TotalSpace.mk' E p (L.symm y) from
    e.symm_apply_eq_mk_continuousLinearEquivAt_symm p pb y] at push
  apply mem_closure_of_tendsto push
  filter_upwards with n
  change J.symm (x (φ n),v (φ n)) ∈ normalPhases N S
  rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ (hx (φ n)).1]
  refine ⟨(hx (φ n)).2,‖w (φ n)‖⁻¹,?_⟩
  change (A (φ n)).symm (v (φ n)) = _
  simp only [v,w,map_smul,ContinuousLinearEquiv.symm_apply_apply]

variable (leaf : NullLeaf g D hs T N S)

include leaf in
theorem Incident.flow (h : Incident N S p k) {s : ℝ}
    (ds : s ∈ geodesicTimeDomain D hs (TotalSpace.mk' E p k)) :
    let z := (maximalGeodesicFlow D hs).flow s (TotalSpace.mk' E p k)
    Incident N S z.1 z.2 := by
  let F := maximalGeodesicFlow D hs
  let u := TotalSpace.mk' E p k
  have cp : Continuous (fun z : TM => (s,z)) := continuous_const.prodMk continuous_id
  have op := F.open_domain.mem_nhds (show (s,u) ∈ F.domain from ds)
  have cf : ContinuousAt (F.flow s) u :=
    (F.smooth.continuousOn.continuousAt op).comp (f := fun z => (s,z)) cp.continuousAt
  apply closure_map_at (f := F.flow s) h cf
  filter_upwards [cp.continuousAt.preimage_mem_nhds op] with z dz hz
  obtain ⟨q,v⟩ := z
  obtain ⟨hq,r,hr⟩ := hz
  have nn := (leaf q hq).2.1
  change v = r • N q at hr
  have orth : g.form q (N q) v = 0 := by rw [hr,map_smul,nn,smul_zero]
  have null : g.form q v v = 0 := by simp only [hr,map_smul,smul_apply,nn,smul_zero]
  have stay := (leaf q hq).2.2.2.2 v orth s dz
  exact ⟨stay.1,stay.2 null⟩

end TruthMines.Results.ErgoregionNullLifetime
