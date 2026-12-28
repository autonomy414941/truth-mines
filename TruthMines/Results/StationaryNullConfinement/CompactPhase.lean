module

public import TruthMines.Results.StationaryNullConfinement.Family

/-! Sequential compactness in a bundle chart. Rescale both the chart
velocity and the constant 1, retaining a finite nonzero projective limit. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {p : M}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric

theorem first_countable (F X : Type*) [TopologicalSpace F] [FirstCountableTopology F]
    [TopologicalSpace X] [ChartedSpace F X] : FirstCountableTopology X := by
  refine ⟨fun x => ?_⟩
  rw [← (chartAt F x).symm_map_nhds_eq (mem_chart_source F x)]
  infer_instance

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem tangent_limit {u : ℕ → TM} {v : TangentSpace I₀ p}
    (base : Tendsto (fun n => (u n).1) atTop (𝓝 p))
    (coord : Tendsto (fun n => (trivializationAt E (TangentSpace I₀) p (u n)).2)
      atTop (𝓝 ((trivializationAt E (TangentSpace I₀) p) (TotalSpace.mk' E p v)).2)) :
    Tendsto u atTop (𝓝 (TotalSpace.mk' E p v)) := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  let J := e.toOpenPartialHomeomorph
  let w := TotalSpace.mk' E p v
  have cw : w ∈ J.source := e.mem_source.mpr pb
  have c : Tendsto (J ∘ u) atTop (𝓝 (J w)) := by
    have lim : Tendsto (fun n => ((u n).1,(e (u n)).2)) atTop (𝓝 (p,(e w).2)) :=
      base.prodMk_nhds coord
    rw [show J w = (p,(e w).2) from Prod.ext (e.coe_fst cw) rfl]
    apply lim.congr'
    filter_upwards [base.eventually (e.open_baseSet.eventually_mem pb)] with n hn
    exact Prod.ext (e.coe_fst (e.mem_source.mpr hn)).symm rfl
  have t := (J.symm.continuousAt (J.map_source cw)).tendsto.comp c
  rw [J.left_inv cw] at t
  apply t.congr'
  filter_upwards [base.eventually (e.open_baseSet.eventually_mem pb)] with n hn
  exact J.left_inv (e.mem_source.mpr hn)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem tangent_lift {u : ℕ → TM} {v : E}
    (base : Tendsto (fun n => (u n).1) atTop (𝓝 p))
    (coord : Tendsto (fun n => (trivializationAt E (TangentSpace I₀) p (u n)).2)
      atTop (𝓝 v)) :
    ∃ w : TangentSpace I₀ p,
    Tendsto u atTop (𝓝 (TotalSpace.mk' E p w)) ∧
    (trivializationAt E (TangentSpace I₀) p (TotalSpace.mk' E p w)).2 = v := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  let L := e.continuousLinearEquivAt ℝ p pb
  have eq : (e (TotalSpace.mk' E p (L.symm v))).2 = v := L.apply_symm_apply v
  exact ⟨L.symm v,tangent_limit base (by rw [show (trivializationAt E (TangentSpace I₀) p
    (TotalSpace.mk' E p (L.symm v))).2 = v from eq]; exact coord),eq⟩

omit [CompleteSpace E] [T2Space M] in
theorem rescale_sequence (f : ℕ → E) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℝ) (c : ℝ) (y : E), StrictMono φ ∧
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 c) ∧
      Tendsto (fun n => a n • f (φ n)) atTop (𝓝 y) ∧ 1 - ‖y‖ = c := by
  let a := fun n => (1 + ‖f n‖)⁻¹
  have pos (n) : 0 < a n := by unfold a; positivity
  let v := fun n => a n • f n
  have val (n) : 1 - ‖v n‖ = a n := by
    rw [show v n = a n • f n from rfl,norm_smul,Real.norm_of_nonneg (pos n).le]
    unfold a
    field_simp
    ring
  have ball (n) : v n ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [pos n,val n]
  obtain ⟨y,_,φ,mono,t⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq ball
  refine ⟨φ,a ∘ φ,1-‖y‖,y,mono,fun n => pos _,?_,t,rfl⟩
  exact (tendsto_const_nhds.sub t.norm).congr (fun n => val _)

/-! Compactness of normalized phases, using only the spacelike-clock
condition. This works for both the normal and the transverse tangent vector. -/

include split in
omit [CompleteSpace E] [T2Space M] in
theorem phase_subsequence {u : ℕ → TM} {a b : ℝ}
    (base : Tendsto (fun n => (u n).1) atTop (𝓝 p))
    (clk : ∀ i, clock τ (u i) = a) (sq : ∀ i, square g₀ (u i) = b) :
    ∃ (v : TangentSpace I₀ p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 (TotalSpace.mk' E p v)) := by
  let e := trivializationAt E (TangentSpace I₀) p
  have pb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) _
  let f := fun n => (e (u n)).2
  obtain ⟨φ,d,c,y,mono,pos,dc,dy,norm⟩ := rescale_sequence f
  have t := base.comp mono.tendsto_atTop
  let z := fun n => scaleVector (d n) (u (φ n))
  have dz : Tendsto (fun n => (e (z n)).2) atTop (𝓝 y) := by
    apply dy.congr'
    filter_upwards [t.eventually (e.open_baseSet.eventually_mem pb)] with n hn
    exact ((e.linear ℝ hn).map_smul (d n) (u (φ n)).2).symm
  obtain ⟨v,tv,hv⟩ := tangent_lift (u := z) t dz
  let w := TotalSpace.mk' E p v
  have hc : c ≠ 0 := by
    intro hc
    have vv : v ≠ 0 := by
      intro v0
      have hy : y = 0 := hv.symm.trans (by
        rw [v0]
        exact (e.linear ℝ pb).map_zero)
      rw [hc,hy,norm_zero,sub_zero] at norm
      exact one_ne_zero norm
    have a0 : clock τ w = 0 := by
      refine tendsto_nhds_unique ((clock_continuous split).continuousAt.tendsto.comp tv) ?_
      have lim : Tendsto (fun i => d i * a) atTop (𝓝 0) := by
        simpa only [hc,zero_mul] using dc.mul_const a
      apply lim.congr
      intro i
      change d i * a = mvfderiv I₀ τ (u (φ i)).1 (d i • (u (φ i)).2)
      rw [map_smul,smul_eq_mul,← clk (φ i)]
      rfl
    have b0 : square g₀ w = 0 := by
      refine tendsto_nhds_unique ((square_continuous g₀).continuousAt.tendsto.comp tv) ?_
      have lim : Tendsto (fun i => d i * (d i * b)) atTop (𝓝 0) := by
        simpa only [hc,zero_mul] using dc.mul (dc.mul_const b)
      apply lim.congr
      intro i
      change d i * (d i * b) = G.form (u (φ i)).1 (d i • (u (φ i)).2) (d i • (u (φ i)).2)
      rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← sq (φ i)]
      rfl
    exact (split.2.1 p v vv a0).ne' b0
  have back : Tendsto (f ∘ φ) atTop (𝓝 (c⁻¹ • y)) := by
    refine ((dc.inv₀ hc).smul dy).congr (fun n => ?_)
    exact inv_smul_smul₀ (pos n).ne' _
  obtain ⟨v',tv',_⟩ := tangent_lift (u := u ∘ φ) t back
  exact ⟨v',φ,mono,tv'⟩

include split in
omit [CompleteSpace E] [T2Space M] in
theorem cut_subsequence {K : Set M} (compact : IsCompact K)
    {u : ℕ → TM} (base : ∀ i, (u i).1 ∈ K)
    (clk : ∀ i, clock τ (u i) = 0) (sq : ∀ i, square g₀ (u i) = 1) :
    ∃ (z : TM) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z) := by
  let : FirstCountableTopology M := first_countable E M
  obtain ⟨p,_,φ,mono,toP⟩ := compact.tendsto_subseq base
  obtain ⟨v,ψ,mono',lim⟩ := phase_subsequence split (u := u ∘ φ) toP
    (fun i => clk _) (fun i => sq _)
  exact ⟨TotalSpace.mk' E p v,φ ∘ ψ,mono.comp mono',lim⟩

end TruthMines.Results.StationaryNullConfinement
