module

public import TruthMines.Results.TrappedSurfaceVisibility.AreaMeasure
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Boundary
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.GlobalGauss
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Restriction

/-!
# First-Arrival Boundary Rays, `S`-Orthogonality, Transversality, and Single-Hit Uniqueness

For a compact boundaryless embedded spacelike `2`-surface `S ⊂ M` and an achronal incoming null
hypersurface sheet `N ⊂ M \ S` starting outside `J^+(S)` in a globally hyperbolic four-dimensional
spacetime `(M, g)`:

1. `T.causalFuture K` is closed for every compact `K ⊆ M`;
2. Every positive-length causal chain in `(M, g)` implies chronological precedence (`I^+(p)`), so
   every causal chain to `∂J^+(S)` or between points of an achronal set has length `0`;
3. Every generator `y ∈ B₀` whose end cut reaches `J^+(S)` has a well-defined first-arrival time
   `τ_*(y) ∈ (0, τ_end(y)]` with `N.Φ(y, τ_*(y)) ∈ frontier (J^+(S)) \ S`;
4. Every point `q ∈ frontier (J^+(S)) \ S` is reached by a maximizing future-directed `S`-orthogonal
   null geodesic `exp(ν₀)` (`IsFutureNullNormal g T W.ι x₀ ν₀`) staying out of `I^+(S)` on `[0, 1]`;
5. Every future-directed null geodesic from `S` hitting `N` is strictly transverse to `N`
   (`g(γ'(s₀), K_q) < 0`) and intersects `N.Φ '' sheetDomain N.τ_end` at most once across all `s > 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)
attribute [local instance] tangentProductCharts tangentProductManifold

/-! ### 1. Closedness of `J^+(K)` for Compact `K` and Zero-Length Chains on `∂J^+(K)` / Achronal Sets -/

/-- In a globally hyperbolic spacetime, `T.causalFuture K` is closed for every compact `K ⊆ M`. -/
theorem isClosed_causalFuture_of_isCompact
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (hgh : IsGloballyHyperbolic T) {K : Set M} (hK : IsCompact K) :
    IsClosed (T.causalFuture K) := by
  rw [← closure_subset_iff_isClosed]
  intro q hq
  by_contra hnot
  have hC_closed : IsClosed {z : M × M | T.Causal z.1 z.2} :=
    (globallyHyperbolic_causal_simplicity hgh.1 hgh.2).2
  have hC_open : IsOpen ({z : M × M | T.Causal z.1 z.2}ᶜ) := hC_closed.isOpen_compl
  have hdisj : ∀ p ∈ K, (p, q) ∈ ({z : M × M | T.Causal z.1 z.2}ᶜ) :=
    fun p hp hc => hnot ⟨p, hp, hc⟩
  have hex : ∀ p : K, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ q ∈ V ∧
      U ×ˢ V ⊆ ({z : M × M | T.Causal z.1 z.2}ᶜ) :=
    fun p => isOpen_prod_iff.mp hC_open p.1 q (hdisj p.1 p.2)
  choose U V hUo hVo hpU hqV hUV using hex
  have hcov : K ⊆ ⋃ p : K, U p := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo hcov
  let V_all : Set M := ⋂ p ∈ F, V p
  have hV_open : IsOpen V_all := isOpen_biInter_finset fun p _ => hVo p
  have hq_all : q ∈ V_all := Set.mem_iInter₂.mpr fun p _ => hqV p
  obtain ⟨z, hzV, p₀, hp₀K, hp₀z⟩ :=
    mem_closure_iff_nhds.mp hq V_all (hV_open.mem_nhds hq_all)
  obtain ⟨p_i, hp_iF, hp₀U⟩ := Set.mem_iUnion₂.mp (hF hp₀K)
  have hzVi : z ∈ V p_i := Set.mem_iInter₂.mp hzV p_i hp_iF
  exact (hUV p_i ⟨hp₀U, hzVi⟩) (show (p₀, z) ∈ {w : M × M | T.Causal w.1 w.2} from hp₀z)

/-- In a globally hyperbolic spacetime, any positive-length causal chain yields chronological
precedence `T.Chronological p q`. -/
theorem positive_length_chain_imp_chronological
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T) {p q : M}
    (P : T.CausalChainWithin univ p q) (hpos : 0 < P.length) :
    T.Chronological p q := by
  obtain ⟨P_max, haff, hmax⟩ :=
    global_chain_maximum hgh.1 hs hcompat ht P.ambient_causal (hgh.2 p q)
  have hpos_max : 0 < P_max.length := lt_of_lt_of_le hpos (hmax P)
  rcases maximal_affine_chain_single hs hcompat ht P_max haff hmax with ⟨_, hlen0⟩ | ⟨c, hc, hgc, hlen⟩
  · linarith
  · have htl := c.timelike_of_affine_positive_length hcompat hgc hc (hlen.symm ▸ hpos_max)
    exact TimeOrientation.TimelikePiece.chronological ⟨c, htl⟩

/-- Every causal chain between points not chronologically related has proper-time length `0`. -/
theorem chain_length_eq_zero_of_not_chronological
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T) {p q : M}
    (hnot : ¬ T.Chronological p q) (P : T.CausalChainWithin univ p q) :
    P.length = 0 := by
  refine le_antisymm ?_ P.length_nonneg
  by_contra hlt
  rw [not_le] at hlt
  exact hnot (positive_length_chain_imp_chronological D hcompat ht hs hgh P hlt)

/-! ### 2. First-Arrival Time Along Incoming Null Sheet Generators -/

/-- Set of arrival affine parameters `τ ∈ [0, τ_end(y)]` along generator `y` reaching `J^+(S_set)`. -/
def arrivalTimes
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀) (y : B₀) : Set ℝ :=
  {τ ∈ Icc (0 : ℝ) (N.τ_end y) | N.Φ (y, τ) ∈ T.causalFuture S_set}

/-- First-arrival affine parameter `τ_*(y) = sInf (arrivalTimes N y)` along generator `y ∈ B₀`. -/
def firstArrivalTime
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀) (y : B₀) : ℝ :=
  sInf (arrivalTimes N y)

/-- For compact `S_set`, every generator `y ∈ B₀` whose end cut reaches `J^+(S_set)` enters
`J^+(S_set)` at a unique minimal parameter `τ_*(y) ∈ (0, τ_end(y)]`, landing in
`frontier (T.causalFuture S_set) \ S_set`. -/
theorem firstArrival_spec
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    (hgh : IsGloballyHyperbolic T)
    {S_set : Set M} (hS_comp : IsCompact S_set)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀)
    {y : B₀} (hy : N.endCut y ∈ T.causalFuture S_set) :
    let τ_star := firstArrivalTime N y
    0 < τ_star ∧
    τ_star ≤ N.τ_end y ∧
    (y, τ_star) ∈ sheetDomain N.τ_end ∧
    N.Φ (y, τ_star) ∈ frontier (T.causalFuture S_set) ∧
    N.Φ (y, τ_star) ∉ S_set := by
  let A := arrivalTimes N y
  let τ_star := firstArrivalTime N y
  have hJ_closed : IsClosed (T.causalFuture S_set) :=
    isClosed_causalFuture_of_isCompact hgh hS_comp
  have hend_mem : N.τ_end y ∈ A := ⟨⟨N.nonneg_τ y, le_rfl⟩, hy⟩
  have hne : A.Nonempty := ⟨N.τ_end y, hend_mem⟩
  have hbdd : BddBelow A := ⟨0, fun _ hτ => hτ.1.1⟩
  have hcl : τ_star ∈ closure A := csInf_mem_closure hne hbdd
  have hIcc : τ_star ∈ Icc (0 : ℝ) (N.τ_end y) :=
    isClosed_Icc.closure_subset_iff.mpr (fun _ hτ => hτ.1) hcl
  have hdom : (y, τ_star) ∈ sheetDomain N.τ_end := hIcc
  have hU_mem : (y, τ_star) ∈ N.U_sheet := N.domain_sub hdom
  have hγ_cont : ContinuousAt (fun τ : ℝ => N.Φ (y, τ)) τ_star := by
    have hΦ_at : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ N.Φ (y, τ_star) :=
      N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hU_mem)
    exact (hΦ_at.comp τ_star (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have hΦ_mem : N.Φ (y, τ_star) ∈ T.causalFuture S_set := by
    rw [← hJ_closed.closure_eq]
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨τ', hτ'V, hτ'A⟩ := mem_closure_iff_nhds.mp hcl _ (hγ_cont.preimage_mem_nhds hV)
    exact ⟨N.Φ (y, τ'), hτ'V, hτ'A.2⟩
  have hpos : 0 < τ_star := by
    refine lt_of_le_of_ne hIcc.1 ?_
    intro h0
    exact N.start_outside y (h0 ▸ hΦ_mem)
  have hnot_int : N.Φ (y, τ_star) ∉ interior (T.causalFuture S_set) := by
    intro hint
    have hpre : (fun τ : ℝ => N.Φ (y, τ)) ⁻¹' interior (T.causalFuture S_set) ∈ 𝓝 τ_star :=
      hγ_cont.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let δ := min (ε / 2) (τ_star / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    let τ' := τ_star - δ
    have hτ'_lt : τ' < τ_star := by dsimp only [τ']; linarith
    have hτ'_nonneg : 0 ≤ τ' := by
      have h1 : δ ≤ τ_star / 2 := min_le_right _ _
      dsimp only [τ']; linarith
    have hτ'_ball : τ' ∈ Metric.ball τ_star ε := by
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      rw [Metric.mem_ball, Real.dist_eq]
      have heq : τ' - τ_star = -δ := by dsimp only [τ']; ring
      rw [heq, abs_neg, abs_of_pos hδ]
      linarith
    have hτ'_A : τ' ∈ A :=
      ⟨⟨hτ'_nonneg, hτ'_lt.le.trans hIcc.2⟩, interior_subset (hball hτ'_ball)⟩
    exact hτ'_lt.not_ge (csInf_le hbdd hτ'_A)
  have hfront : N.Φ (y, τ_star) ∈ frontier (T.causalFuture S_set) :=
    ⟨subset_closure hΦ_mem, hnot_int⟩
  have hnot_S : N.Φ (y, τ_star) ∉ S_set := fun hS =>
    Set.disjoint_left.mp N.disjoint_surface hS ⟨(y, τ_star), hdom, rfl⟩
  exact ⟨hpos, hIcc.2, hdom, hfront, hnot_S⟩

/-! ### 3. Maximizing `S`-Orthogonal Null Geodesics Reaching `frontier (J^+(S)) \ S` -/

/-- Two smooth curves into `M` agreeing on a nondegenerate closed interval `[a, b]` have equal
velocities at every `s₀ ∈ [a, b]`. -/
lemma curveVelocity_eq_of_eqOn_Icc
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {f₁ f₂ : ℝ → M} {a b s₀ : ℝ} (hab : a < b) (hs₀ : s₀ ∈ Icc a b)
    (hf₁ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ f₁ s₀)
    (hf₂ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ f₂ s₀)
    (heq : EqOn f₁ f₂ (Icc a b)) :
    (curveVelocity (I := I₄) f₁ s₀ : V₄) = curveVelocity (I := I₄) f₂ s₀ := by
  let e := chartAt V₄ (f₁ s₀)
  have he : e ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas (f₁ s₀)
  have hp₁ : f₁ s₀ ∈ e.source := mem_chart_source V₄ (f₁ s₀)
  have hp₂ : f₂ s₀ ∈ e.source := heq hs₀ ▸ hp₁
  have hd₁ : HasDerivWithinAt (fun s => e (f₁ s)) (chartVelocity e f₁ s₀) (Icc a b) s₀ :=
    (chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he hp₁) hf₁).hasDerivWithinAt
  have hd₂ : HasDerivWithinAt (fun s => e (f₂ s)) (chartVelocity e f₂ s₀) (Icc a b) s₀ :=
    (chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he hp₂) hf₂).hasDerivWithinAt
  have hd₂' : HasDerivWithinAt (fun s => e (f₁ s)) (chartVelocity e f₂ s₀) (Icc a b) s₀ :=
    hd₂.congr (fun s hs => congrArg e (heq hs)) (congrArg e (heq hs₀))
  have hcv : chartVelocity e f₁ s₀ = chartVelocity e f₂ s₀ :=
    (uniqueDiffOn_Icc hab s₀ hs₀).eq_deriv _ hd₁ hd₂'
  unfold chartVelocity at hcv
  rw [← heq hs₀] at hcv
  exact (AtlasChart.deriv_invertible e he hp₁).injective hcv

/-- Reverse-radial chronological precedence: in any normal chart `N_r` centered at `r`, if `w` lies
in `N_r.exp.source` with `g_r(w, w) < 0` and `-w` future-directed (`g_r(T_r, -w) < 0`), then
`s ↦ N_r.exp ((1 - s) • w)` is a future-timelike curve from `N_r.exp w` to `r`. -/
lemma reverse_radial_chronological
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) {r : M}
    (N_r : NormalChartAt g r) {w : V₄} (hw : w ∈ N_r.exp.source)
    (hww : g.form r w w < 0) (hTw : g.form r (T.field r) (-w) < 0) :
    T.Chronological (N_r.exp w) r := by
  let line : ℝ → V₄ := fun s => (1 - s) • w
  let η : ℝ → M := fun s => N_r.exp (line s)
  have hline_mem : ∀ s ∈ Icc (0 : ℝ) 1, line s ∈ N_r.exp.source := fun s hs =>
    N_r.radial_mem hw ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hline_deriv : ∀ s : ℝ, HasDerivAt line (-w) s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
      · rfl
      · norm_num
    simpa [neg_one_smul] using h1.smul_const w
  have hη_smooth : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η s := fun s hs =>
    (contMDiffAt_symm_of_mem_maximalAtlas N_r.atlas (hline_mem s hs)).comp s
      (((contDiff_const.sub contDiff_id).smul contDiff_const).contDiffAt.contMDiffAt)
  have hη_vel : ∀ s ∈ Icc (0 : ℝ) 1,
      (curveVelocity (I := I₄) η s : V₄) =
        -(mfderiv I₄ I₄ (N_r.exp : V₄ → M) (line s) w : V₄) := by
    intro s hs
    have hexp_md : MDifferentiableAt I₄ I₄ (N_r.exp : V₄ → M) (line s) :=
      (contMDiffAt_symm_of_mem_maximalAtlas N_r.atlas (hline_mem s hs)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (N_r.exp : V₄ → M)) (f := line) s hexp_md
      (hline_deriv s).differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd_line : (mfderiv 𝓘(ℝ, ℝ) I₄ line s (1 : ℝ) : V₄) = -w := by
      rw [mfderiv_eq_fderiv]
      exact (hline_deriv s).deriv
    unfold curveVelocity
    change (mfderiv 𝓘(ℝ, ℝ) I₄ ((N_r.exp : V₄ → M) ∘ line) s (1 : ℝ) : V₄) = _
    rw [hcomp, hd_line, map_neg]
  have hη_sq : ∀ s ∈ Icc (0 : ℝ) 1,
      g.form (η s) (curveVelocity (I := I₄) η s) (curveVelocity (I := I₄) η s) < 0 := by
    intro s hs
    have hvel := hη_vel s hs
    have hsq := N_r.radial_square hw (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change g.form (η s) (curveVelocity (I := I₄) η s) (curveVelocity (I := I₄) η s) < 0
    have heq : g.form (η s) (curveVelocity (I := I₄) η s) (curveVelocity (I := I₄) η s) =
        g.form (N_r.exp (line s)) (mfderiv I₄ I₄ (N_r.exp : V₄ → M) (line s) w)
          (mfderiv I₄ I₄ (N_r.exp : V₄ → M) (line s) w) := by
      change g.form (η s) (show TangentSpace I₄ (η s) from (curveVelocity (I := I₄) η s : V₄))
        (show TangentSpace I₄ (η s) from (curveVelocity (I := I₄) η s : V₄)) = _
      rw [hvel]
      simp [η, map_neg]
    rw [heq]
    exact hsq.trans_lt hww
  let f_pair : ℝ → ℝ := fun s =>
    g.form (η s) (T.field (η s)) (curveVelocity (I := I₄) η s)
  have hf_cont : ContinuousOn f_pair (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.2
    let b_map : Icc (0 : ℝ) 1 → M := fun s => η s.1
    have hb_cont : Continuous b_map := continuous_iff_continuousAt.mpr fun s =>
      (hη_smooth s.1 s.2).continuousAt.comp continuous_subtype_val.continuousAt
    have hlift_cont : Continuous (fun s : Icc (0 : ℝ) 1 => tangentLift (E := V₄) η s.1) :=
      continuous_iff_continuousAt.mpr fun s =>
        (tangentLift_smoothAt (hη_smooth s.1 s.2)).continuousAt.comp
          continuous_subtype_val.continuousAt
    exact g.toPseudoRiemannianMetric.continuous_pair hb_cont (T.continuous.comp hb_cont) hlift_cont
  have hf_ne : ∀ s ∈ Icc (0 : ℝ) 1, f_pair s ≠ 0 := by
    intro s hs hz
    have hsq := hη_sq s hs
    have hnz : curveVelocity (I := I₄) η s ≠ 0 := fun h0 => by rw [h0] at hsq; simp at hsq
    exact (ObserverFrame.positive_perpendicular g (T.timelike (η s)) hnz hz).not_gt hsq
  have hf1 : f_pair 1 < 0 := by
    have hvel1 := hη_vel 1 ⟨zero_le_one, le_rfl⟩
    have hline1 : line 1 = 0 := by simp [line]
    have hη1 : η 1 = r := by simp [η, hline1, N_r.exp_zero]
    have hvel1' : (curveVelocity (I := I₄) η 1 : V₄) = -w := by
      rw [hvel1, hline1, N_r.derivative_zero]
      rfl
    dsimp only [f_pair]
    revert hvel1'
    rw [hη1]
    intro hvel1'
    change g.form r (T.field r) (show TangentSpace I₄ r from (curveVelocity (I := I₄) η 1 : V₄)) < 0
    rw [hvel1']
    exact hTw
  have hf_neg : ∀ s ∈ Icc (0 : ℝ) 1, f_pair s < 0 := by
    intro s hs
    by_contra hge
    rw [not_lt] at hge
    have hiv := intermediate_value_Icc' hs.2 (hf_cont.mono (Icc_subset_Icc_left hs.1))
    obtain ⟨u, hu, hfu⟩ := hiv (show (0 : ℝ) ∈ Icc (f_pair 1) (f_pair s) from ⟨hf1.le, hge⟩)
    exact hf_ne u ⟨hs.1.trans hu.1, hu.2⟩ hfu
  let piece : SmoothCurvePiece I₄ (N_r.exp w) r :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := η
      start_eq := by simp [η, line]
      finish_eq := by simp [η, line, N_r.exp_zero]
      smooth := hη_smooth }
  have htl : piece.IsFutureTimelike T :=
    ⟨fun s hs => (hη_smooth s hs).contMDiffWithinAt, fun s hs => ⟨hη_sq s hs, hf_neg s hs⟩⟩
  exact TimeOrientation.TimelikePiece.chronological ⟨piece, htl⟩

/-- First-variation `S`-orthogonality via Gauss's lemma on a reverse normal chart: any future-causal
affine null geodesic `c` on `[0, 1]` from `W.ι x₀` to `q ∉ I^+(S)` has initial velocity orthogonal
to `dι_{x₀}(T_{x₀} S)`. -/
theorem surface_orthogonality_of_frontier_geodesic
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {x₀ : S} {q : M} (hq_not_chron : q ∉ T.chronologicalFuture (Set.range W.ι))
    (c : SmoothCurvePiece I₄ (W.ι x₀) q)
    (hstart : c.start = 0) (hfinish : c.finish = 1)
    (hc : c.IsFutureCausal T) (hgc : c.IsAffineGeodesic D)
    (hnull : ∀ s ∈ Icc (0 : ℝ) 1,
      g.form (c.curve s) (curveVelocity (I := I₄) c.curve s)
        (curveVelocity (I := I₄) c.curve s) = 0) :
    IsFutureNullNormal g T W.ι x₀
      (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) c.curve 0 : V₄)) := by
  let p₀ : M := W.ι x₀
  let ν : TangentSpace I₄ p₀ :=
    show TangentSpace I₄ p₀ from (curveVelocity (I := I₄) c.curve 0 : V₄)
  have h0_mem : (0 : ℝ) ∈ Icc c.start c.finish := by
    rw [hstart, hfinish]; exact ⟨le_rfl, zero_le_one⟩
  have hc0 : c.curve 0 = p₀ := by rw [← hstart]; exact c.start_eq
  have hν_ne : ν ≠ 0 := by
    have hne := (hc 0 h0_mem).2
    intro h0
    exact hne (congrArg (fun z : TangentSpace I₄ p₀ => (z : V₄)) h0)
  have hν_fc : g.FutureCausalAt (T.field p₀) ν := by
    have hfc := (hc 0 h0_mem).1
    revert hfc
    rw [hc0]
    exact fun hfc => hfc
  have hν_null : g.form p₀ ν ν = 0 := by
    have hn := hnull 0 ⟨le_rfl, zero_le_one⟩
    revert hn
    rw [hc0]
    exact fun hn => hn
  refine ⟨hν_ne, hν_fc, hν_null, ?_⟩
  intro w
  obtain ⟨chart, δ, atlas, _, _, sub, _, hp₀W, _, ⟨F⟩⟩ :=
    whitehead_convex_normal_neighborhood D hs p₀ isOpen_univ (mem_univ p₀)
  let R : ConvexNormalRegion D := ⟨chart, Metric.ball (chart p₀) δ, atlas, Metric.isOpen_ball, sub, F⟩
  obtain ⟨t, ht_Ioo, ct⟩ := c.exists_initial_cut R.isOpen_region hp₀W
  have ht0 : 0 < t := by have h := ht_Ioo.1; rwa [hstart] at h
  have ht1 : t < 1 := by have h := ht_Ioo.2; rwa [hfinish] at h
  let r : M := c.curve t
  have hrR : r ∈ R.region := ct ⟨by rw [hstart]; exact ht0.le, le_rfl⟩
  have hr_not_chron : r ∉ T.chronologicalFuture (Set.range W.ι) := by
    rintro ⟨p_s, hp_s, hchr⟩
    have htail : T.CausalPiece r q := by
      let c_tail : SmoothCurvePiece I₄ r q :=
        { start := t
          finish := c.finish
          ordered := ht_Ioo.2
          curve := c.curve
          start_eq := rfl
          finish_eq := c.finish_eq
          smooth := fun u hu => c.smooth u ⟨ht_Ioo.1.le.trans hu.1, hu.2⟩ }
      have hc_tail : c_tail.IsFutureCausal T := fun u hu =>
        hc u ⟨ht_Ioo.1.le.trans hu.1, hu.2⟩
      exact ⟨c_tail, hc_tail⟩
    exact hq_not_chron ⟨p_s, hp_s, hchr.trans_causal (Relation.ReflTransGen.single htail)⟩
  obtain ⟨N_r, hD_Nr, hT_Nr, _⟩ := R.normalChart_vector hcompat ht ⟨r, hrR⟩
  have hp₀_tgt : p₀ ∈ N_r.exp.target := hT_Nr.symm ▸ hp₀W
  let v₀ : V₄ := N_r.exp.symm p₀
  have hv₀_src : v₀ ∈ N_r.exp.source := N_r.exp.map_target hp₀_tgt
  have hv₀_exp : N_r.exp v₀ = p₀ := N_r.exp.right_inv hp₀_tgt
  obtain ⟨a_r, b_r, ha_r, hb_r, γ_r, hgeo_r, hγr_0, hγr_vel0, hγr_1, hγr_rad⟩ :=
    N_r.radial_geodesic v₀ hv₀_src
  rw [hD_Nr] at hgeo_r
  obtain ⟨a_c, b_c, ha_c, hb_c, hgeo_c⟩ := hgc
  rw [hstart] at ha_c
  rw [hfinish] at hb_c
  let η_c : ℝ → M := c.curve ∘ fun s => (-t) * s + t
  let a_η : ℝ := (t - min b_c (2 * t)) / t
  let b_η : ℝ := (t - a_c) / t
  have ha_η : a_η < 0 := by
    apply div_neg_of_neg_of_pos _ ht0
    have hlt : t < min b_c (2 * t) := lt_min (ht1.trans hb_c) (by linarith)
    linarith
  have hb_η : 1 < b_η := (lt_div_iff₀ ht0).mpr (by linarith)
  have hgeo_η : IsGeodesicOn D η_c (Ioo a_η b_η) := by
    apply hgeo_c.affine_comp isOpen_Ioo isOpen_Ioo (-t) t
    intro s hs_mem
    have h1 : (t - min b_c (2 * t)) < s * t := by
      have := (div_lt_iff₀ ht0).mp hs_mem.1; linarith
    have h2 : s * t < t - a_c := by
      have := (lt_div_iff₀ ht0).mp hs_mem.2; linarith
    have h3 : min b_c (2 * t) ≤ b_c := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hseg := R.family.segment (R.chart r) (R.coordinates_mem hrR)
    (R.chart p₀) (R.coordinates_mem hp₀W)
  have hsymm_r : R.chart.symm (R.chart r) = r := R.chart.left_inv (R.chart_mem hrR)
  have hsymm_p₀ : R.chart.symm (R.chart p₀) = p₀ := R.chart.left_inv (R.chart_mem hp₀W)
  have hη_in_R : ∀ s ∈ Icc (0 : ℝ) 1, η_c s ∈ R.chart.source ∧ R.chart (η_c s) ∈ R.domain := by
    intro s hs_mem
    have hst : (-t) * s + t ∈ Icc c.start t := by
      rw [hstart]
      exact ⟨by nlinarith [hs_mem.1, hs_mem.2, ht0], by nlinarith [hs_mem.1, hs_mem.2, ht0]⟩
    have hmem : η_c s ∈ R.region := ct hst
    exact ⟨R.chart_mem hmem, R.coordinates_mem hmem⟩
  have hγr_in_R : ∀ s ∈ Icc (0 : ℝ) 1, γ_r s ∈ R.chart.source ∧ R.chart (γ_r s) ∈ R.domain := by
    intro s hs_mem
    have hmem : γ_r s ∈ R.region := by
      rw [hγr_rad s hs_mem]
      have h1 : N_r.exp (s • v₀) ∈ N_r.exp.target :=
        N_r.exp.map_source (N_r.radial_mem hv₀_src hs_mem)
      rwa [hT_Nr] at h1
    exact ⟨R.chart_mem hmem, R.coordinates_mem hmem⟩
  have heq_η_seg := hseg.2.2.2.2.2 a_η b_η ha_η hb_η η_c hgeo_η
    (by dsimp [η_c]; rw [mul_zero, zero_add, hsymm_r])
    (by dsimp [η_c]; rw [mul_one, neg_add_cancel, hc0, hsymm_p₀])
    hη_in_R
  have heq_γr_seg := hseg.2.2.2.2.2 a_r b_r ha_r hb_r γ_r hgeo_r
    (hγr_0.trans hsymm_r.symm)
    ((hγr_1.trans hv₀_exp).trans hsymm_p₀.symm)
    hγr_in_R
  have heq_η_γr : EqOn η_c γ_r (Icc (0 : ℝ) 1) :=
    fun s hs_mem => (heq_η_seg hs_mem).trans (heq_γr_seg hs_mem).symm
  have hη_sm : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_c s := fun s hs_mem =>
    hgeo_η.1.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha_η.trans_le hs_mem.1, hs_mem.2.trans_lt hb_η⟩)
  have hγr_sm : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_r s := fun s hs_mem =>
    hgeo_r.1.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha_r.trans_le hs_mem.1, hs_mem.2.trans_lt hb_r⟩)
  have hvel0_eq : (curveVelocity (I := I₄) η_c 0 : V₄) = v₀ := by
    rw [curveVelocity_eq_of_eqOn_Icc zero_lt_one ⟨le_rfl, zero_le_one⟩
      (hη_sm 0 ⟨le_rfl, zero_le_one⟩) (hγr_sm 0 ⟨le_rfl, zero_le_one⟩) heq_η_γr]
    exact hγr_vel0
  have hη_vel_formula : ∀ s ∈ Icc (0 : ℝ) 1,
      (curveVelocity (I := I₄) η_c s : V₄) =
        (-t) • (curveVelocity (I := I₄) c.curve ((-t) * s + t) : V₄) := by
    intro s hs_mem
    have hst : (-t) * s + t ∈ Icc c.start c.finish := by
      rw [hstart, hfinish]
      exact ⟨by nlinarith [hs_mem.1, hs_mem.2, ht0], by nlinarith [hs_mem.1, hs_mem.2, ht0, ht1]⟩
    exact curveVelocity_affine_comp ((c.smooth _ hst).mdifferentiableAt (by simp))
  have hv₀_formula : v₀ = (-t) • (curveVelocity (I := I₄) c.curve t : V₄) := by
    have h0 := hη_vel_formula 0 ⟨le_rfl, zero_le_one⟩
    have h0_arg : (-t) * (0 : ℝ) + t = t := by ring
    have h0_rhs := congrArg (fun u : ℝ => (-t) • (curveVelocity (I := I₄) c.curve u : V₄)) h0_arg
    exact hvel0_eq.symm.trans (h0.trans h0_rhs)
  have hv₀_null : g.form r v₀ v₀ = 0 := by
    have hnt := hnull t ⟨ht0.le, ht1.le⟩
    change g.form r v₀ v₀ = 0
    rw [hv₀_formula]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (-t) * ((-t) * g.form (c.curve t)
      (curveVelocity (I := I₄) c.curve t) (curveVelocity (I := I₄) c.curve t)) = 0
    rw [hnt, mul_zero, mul_zero]
  have hv₀_future : g.form r (T.field r) (-v₀) < 0 := by
    have hct := hc t ⟨by rw [hstart]; exact ht0.le, by rw [hfinish]; exact ht1.le⟩
    have hneg_ct : g.form r (T.field r) (curveVelocity (I := I₄) c.curve t) < 0 := by
      refine lt_of_le_of_ne hct.1.2 ?_
      intro hz
      exact (ObserverFrame.positive_perpendicular g (T.timelike r) hct.2 hz).not_ge hct.1.1
    have hneg_v₀ : -v₀ = t • (curveVelocity (I := I₄) c.curve t : V₄) := by
      rw [hv₀_formula, neg_smul, neg_neg]
    rw [hneg_v₀]
    simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ht0 hneg_ct
  have hvel1_eq : (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ v₀ : V₄) = (-t) • (ν : V₄) := by
    have hrad1 : (curveVelocity (I := I₄) (N_r.radialPiece v₀ hv₀_src).curve 1 : V₄) =
        (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ v₀ : V₄) := by
      have hrv := congrArg (fun z => (z : V₄))
        (N_r.radialPiece_velocity hv₀_src (t := 1) ⟨zero_le_one, le_rfl⟩)
      have h1_smul := congrArg (fun z : V₄ => (mfderiv I₄ I₄ (N_r.exp : V₄ → M) z v₀ : V₄))
        (one_smul ℝ v₀)
      exact hrv.trans h1_smul
    have heq_rad : EqOn γ_r (N_r.radialPiece v₀ hv₀_src).curve (Icc (0 : ℝ) 1) :=
      fun s hs_mem => hγr_rad s hs_mem
    have h1 := curveVelocity_eq_of_eqOn_Icc zero_lt_one ⟨zero_le_one, le_rfl⟩
      (hγr_sm 1 ⟨zero_le_one, le_rfl⟩)
      ((N_r.radialPiece v₀ hv₀_src).smooth 1 ⟨zero_le_one, le_rfl⟩) heq_rad
    have h2 := curveVelocity_eq_of_eqOn_Icc zero_lt_one ⟨zero_le_one, le_rfl⟩
      (hη_sm 1 ⟨zero_le_one, le_rfl⟩) (hγr_sm 1 ⟨zero_le_one, le_rfl⟩) heq_η_γr
    have h3 := hη_vel_formula 1 ⟨zero_le_one, le_rfl⟩
    have h1_arg : (-t) * (1 : ℝ) + t = 0 := by ring
    have h3_rhs := congrArg (fun u : ℝ => (-t) • (curveVelocity (I := I₄) c.curve u : V₄)) h1_arg
    exact hrad1.symm.trans (h1.symm.trans (h2.symm.trans (h3.trans h3_rhs)))
  -- Construct smooth surface curve `γ_S` through `x₀` with velocity `w`
  let e_S := chartAt V₂ x₀
  have he_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_src : x₀ ∈ e_S.source := mem_chart_source V₂ x₀
  let ξ : V₂ := mfderiv I₂ I₂ e_S x₀ w
  let γ_S : ℝ → S := fun ε => e_S.symm (e_S x₀ + ε • ξ)
  have hγS_0 : γ_S 0 = x₀ := by
    dsimp [γ_S]; rw [zero_smul, add_zero, e_S.left_inv hx₀_src]
  have hline_tgt : (fun ε : ℝ => e_S x₀ + ε • ξ) ⁻¹' e_S.target ∈ 𝓝 (0 : ℝ) := by
    have hcont : Continuous (fun ε : ℝ => e_S x₀ + ε • ξ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds
      (e_S.open_target.mem_nhds (by simpa using e_S.map_source hx₀_src))
  have hγS_sm0 : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_S 0 := by
    have hsymm : ContMDiffAt I₂ I₂ ∞ e_S.symm (e_S x₀ + (0 : ℝ) • ξ) := by
      simpa using contMDiffAt_symm_of_mem_maximalAtlas he_S (e_S.map_source hx₀_src)
    exact hsymm.comp 0 ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt)
  have hγS_vel0 : mfderiv 𝓘(ℝ, ℝ) I₂ γ_S 0 (1 : ℝ) = w := by
    have hline_d : HasDerivAt (fun ε : ℝ => e_S x₀ + ε • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (e_S x₀)
    have hsymm_md : MDifferentiableAt I₂ I₂ e_S.symm (e_S x₀ + (0 : ℝ) • ξ) := by
      simpa using (contMDiffAt_symm_of_mem_maximalAtlas he_S
        (e_S.map_source hx₀_src)).mdifferentiableAt (by simp)
    have hc_S := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₂)
      (g := (e_S.symm : V₂ → S)) (f := fun ε : ℝ => e_S x₀ + ε • ξ) 0
      hsymm_md hline_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hd1 : mfderiv 𝓘(ℝ, ℝ) I₂ (fun ε : ℝ => e_S x₀ + ε • ξ) 0 (1 : ℝ) = ξ := by
      rw [mfderiv_eq_fderiv]; exact hline_d.deriv
    change mfderiv 𝓘(ℝ, ℝ) I₂ ((e_S.symm : V₂ → S) ∘ fun ε : ℝ => e_S x₀ + ε • ξ) 0 (1 : ℝ) = w
    rw [hc_S, hd1]
    have hbase_S : e_S x₀ + (0 : ℝ) • ξ = e_S x₀ := by simp
    have h_symm_eq : mfderiv I₂ I₂ (e_S.symm : V₂ → S) (e_S x₀ + (0 : ℝ) • ξ) ξ =
        mfderiv I₂ I₂ (e_S.symm : V₂ → S) (e_S x₀) ξ := by
      revert hbase_S
      generalize e_S x₀ + (0 : ℝ) • ξ = z_pt
      intro hbase_S
      subst hbase_S
      rfl
    rw [h_symm_eq]
    have he_md : e_S.MDifferentiable I₂ I₂ :=
      ⟨fun z hz => (contMDiffAt_of_mem_maximalAtlas he_S hz).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
       fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas he_S hz).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
    exact (he_md.mfderiv hx₀_src).left_inv w
  let v_curve : ℝ → V₄ := fun ε => N_r.exp.symm (W.ι (γ_S ε))
  have hv_0 : v_curve 0 = v₀ := by dsimp [v_curve]; rw [hγS_0]
  have hv_sm0 : ContDiffAt ℝ ∞ v_curve 0 := by
    have hι_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (W.ι ∘ γ_S) 0 :=
      (W.smooth_ι (γ_S 0)).comp 0 hγS_sm0
    have hexp_inv : ContMDiffAt I₄ I₄ ∞ (N_r.exp.symm : M → V₄) (W.ι (γ_S 0)) := by
      rw [hγS_0]; exact contMDiffAt_of_mem_maximalAtlas N_r.atlas hp₀_tgt
    exact contMDiffAt_iff_contDiffAt.mp (hexp_inv.comp 0 hι_sm)
  have hv_in_tgt : ∀ᶠ ε in 𝓝 (0 : ℝ), W.ι (γ_S ε) ∈ N_r.exp.target := by
    have hcont : ContinuousAt (W.ι ∘ γ_S) 0 := ((W.smooth_ι (γ_S 0)).comp 0 hγS_sm0).continuousAt
    exact hcont.preimage_mem_nhds (N_r.exp.open_target.mem_nhds (by rw [Function.comp_apply, hγS_0]; exact hp₀_tgt))
  have hv_future_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), g.form r (T.field r) (-v_curve ε) < 0 := by
    have hcont : ContinuousAt (fun ε : ℝ => g.form r (T.field r) (-v_curve ε)) 0 := by
      have hlin : Continuous (fun z : V₄ => g.form r (T.field r) (-z)) :=
        (g.form r (T.field r)).continuous.comp continuous_neg
      exact hlin.continuousAt.comp hv_sm0.continuousAt
    exact hcont.eventually_lt continuousAt_const (by rw [hv_0]; exact hv₀_future)
  let f_sq : ℝ → ℝ := fun ε => g.form r (v_curve ε) (v_curve ε)
  have hf_min : ∀ᶠ ε in 𝓝 (0 : ℝ), f_sq 0 ≤ f_sq ε := by
    have hf0 : f_sq 0 = 0 := by dsimp [f_sq]; rw [hv_0]; exact hv₀_null
    rw [hf0]
    filter_upwards [hv_in_tgt, hv_future_ev] with ε hε_tgt hε_fut
    by_contra hneg
    rw [not_le] at hneg
    have hε_src : v_curve ε ∈ N_r.exp.source := N_r.exp.map_target hε_tgt
    have hchr := reverse_radial_chronological T N_r hε_src hneg hε_fut
    rw [N_r.exp.right_inv hε_tgt] at hchr
    exact hr_not_chron ⟨W.ι (γ_S ε), ⟨γ_S ε, rfl⟩, hchr⟩
  have hf_deriv : HasDerivAt f_sq (2 * g.form r v₀ (deriv v_curve 0)) 0 := by
    have hvd : HasDerivAt v_curve (deriv v_curve 0) 0 :=
      (hv_sm0.differentiableAt (by simp)).hasDerivAt
    let B_r : V₄ →L[ℝ] V₄ →L[ℝ] ℝ := g.form r
    have hL : HasDerivAt (fun ε : ℝ => B_r (v_curve ε)) (B_r (deriv v_curve 0)) 0 :=
      (B_r.hasFDerivAt (x := v_curve 0)).comp_hasDerivAt 0 hvd
    have hbilin : HasDerivAt f_sq
        (B_r (deriv v_curve 0) (v_curve 0) + B_r (v_curve 0) (deriv v_curve 0)) 0 :=
      hL.clm_apply hvd
    have hsym_B : B_r (deriv v_curve 0) v₀ = B_r v₀ (deriv v_curve 0) :=
      g.symmetric r (deriv v_curve 0) v₀
    convert hbilin using 1
    rw [hv_0, hsym_B]
    change 2 * B_r v₀ (deriv v_curve 0) =
      B_r v₀ (deriv v_curve 0) + B_r v₀ (deriv v_curve 0)
    ring
  have horth_r : g.form r v₀ (deriv v_curve 0) = 0 := by
    have h0 : deriv f_sq 0 = 0 := IsLocalMin.deriv_eq_zero hf_min
    rw [hf_deriv.deriv] at h0
    linarith
  have hexp_deriv : (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ (deriv v_curve 0) : V₄) =
      (mfderiv I₂ I₄ W.ι x₀ w : V₄) := by
    have hev : (fun ε : ℝ => N_r.exp (v_curve ε)) =ᶠ[𝓝 (0 : ℝ)] (W.ι ∘ γ_S) := by
      filter_upwards [hv_in_tgt] with ε hε
      exact N_r.exp.right_inv hε
    have hexp_md : MDifferentiableAt I₄ I₄ (N_r.exp : V₄ → M) (v_curve 0) := by
      rw [hv_0]
      exact (contMDiffAt_symm_of_mem_maximalAtlas N_r.atlas hv₀_src).mdifferentiableAt (by simp)
    have hvd : HasDerivAt v_curve (deriv v_curve 0) 0 :=
      (hv_sm0.differentiableAt (by simp)).hasDerivAt
    have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (N_r.exp : V₄ → M)) (f := v_curve) 0 hexp_md
      hvd.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hdv1 : mfderiv 𝓘(ℝ, ℝ) I₄ v_curve 0 (1 : ℝ) = deriv v_curve 0 := by
      rw [mfderiv_eq_fderiv]; exact hvd.deriv
    have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := W.ι) (f := γ_S) 0
      ((W.smooth_ι (γ_S 0)).mdifferentiableAt (by simp))
      (hγS_sm0.mdifferentiableAt (by simp)) (1 : ℝ)
    have hev_d := congrArg (fun L => (L (1 : ℝ) : V₄))
      (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I₄))
    change (mfderiv 𝓘(ℝ, ℝ) I₄ ((N_r.exp : V₄ → M) ∘ v_curve) 0 (1 : ℝ) : V₄) =
      (mfderiv 𝓘(ℝ, ℝ) I₄ (W.ι ∘ γ_S) 0 (1 : ℝ) : V₄) at hev_d
    rw [hc1, hdv1] at hev_d
    have h_v0_d : (mfderiv I₄ I₄ (N_r.exp : V₄ → M) (v_curve 0) (deriv v_curve 0) : V₄) =
        (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ (deriv v_curve 0) : V₄) :=
      congrArg (fun z : V₄ => (mfderiv I₄ I₄ (N_r.exp : V₄ → M) z (deriv v_curve 0) : V₄)) hv_0
    rw [h_v0_d] at hev_d
    rw [hev_d, hc2]
    revert hγS_vel0
    rw [hγS_0]
    intro hγS_vel0
    rw [hγS_vel0]
  have hgauss := N_r.gauss v₀ hv₀_src 1 (deriv v_curve 0)
  rw [one_smul, horth_r] at hgauss
  have hgauss' : g.form p₀ ((-t) • ν) (mfderiv I₂ I₄ W.ι x₀ w) = 0 := by
    have h1 : g.form p₀
        (show TangentSpace I₄ p₀ from (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ v₀ : V₄))
        (show TangentSpace I₄ p₀ from (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ (deriv v_curve 0) : V₄)) =
      g.form (N_r.exp v₀)
        (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ v₀)
        (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ (deriv v_curve 0)) := by
      generalize hX : (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ v₀ : V₄) = X
      generalize hY : (mfderiv I₄ I₄ (N_r.exp : V₄ → M) v₀ (deriv v_curve 0) : V₄) = Y
      change g.form p₀ (show TangentSpace I₄ p₀ from X) (show TangentSpace I₄ p₀ from Y) =
        g.form (N_r.exp v₀) (show TangentSpace I₄ (N_r.exp v₀) from X)
          (show TangentSpace I₄ (N_r.exp v₀) from Y)
      rw [hv₀_exp]
    have h2 := congrArg₂ (fun (a b : V₄) =>
      g.form p₀ (show TangentSpace I₄ p₀ from a) (show TangentSpace I₄ p₀ from b))
      hvel1_eq hexp_deriv
    dsimp only at h2
    exact h2.symm.trans (h1.trans hgauss)
  simp only [map_smul, smul_apply, smul_eq_mul] at hgauss'
  have ht_ne : -t ≠ 0 := neg_ne_zero.mpr ht0.ne'
  have hzero : g.form p₀ ν (mfderiv I₂ I₄ W.ι x₀ w) = 0 :=
    (mul_eq_zero.mp hgauss').resolve_left ht_ne
  rw [g.symmetric]
  exact hzero

/-- Every point `q ∈ frontier (J^+(S)) \ S` is reached by a maximizing future-directed `S`-orthogonal
null geodesic `maximalGeodesic D hs (TotalSpace.mk' V₄ (W.ι x₀) ν₀)` on `[0, 1]` whose entire
trajectory on `[0, 1]` stays outside `I^+(S)` (and inside `frontier (J^+(S))`). -/
theorem exists_maximizing_null_normal_to_frontier
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {q : M} (hq_front : q ∈ frontier (T.causalFuture (Set.range W.ι)))
    (hq_not_S : q ∉ Set.range W.ι) :
    ∃ (x₀ : S) (ν₀ : TangentSpace I₄ (W.ι x₀)),
      IsFutureNullNormal g T W.ι x₀ ν₀ ∧
      TotalSpace.mk' V₄ (W.ι x₀) ν₀ ∈ exponentialDomain D hs ∧
      exponential D hs (TotalSpace.mk' V₄ (W.ι x₀) ν₀) = q ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        maximalGeodesic D hs (TotalSpace.mk' V₄ (W.ι x₀) ν₀) s ∉
          T.chronologicalFuture (Set.range W.ι) := by
  have hS_comp : IsCompact (Set.range W.ι) := isCompact_range W.smooth_ι.continuous
  have hJ_closed : IsClosed (T.causalFuture (Set.range W.ι)) :=
    isClosed_causalFuture_of_isCompact hgh hS_comp
  have hq_causalFuture : q ∈ T.causalFuture (Set.range W.ι) := by
    rw [← hJ_closed.closure_eq]
    exact frontier_subset_closure hq_front
  have hq_not_chron : q ∉ T.chronologicalFuture (Set.range W.ι) := by
    rw [T.chronologicalFuture_eq_interior_causalFuture]
    exact hq_front.2
  obtain ⟨p_s, ⟨x₀, rfl⟩, hcausal⟩ := hq_causalFuture
  have hneq : W.ι x₀ ≠ q := fun heq => hq_not_S (heq ▸ ⟨x₀, rfl⟩)
  obtain ⟨P_max, haff, hmax⟩ :=
    global_chain_maximum hgh.1 hs hcompat ht hcausal (hgh.2 (W.ι x₀) q)
  rcases maximal_affine_chain_single hs hcompat ht P_max haff hmax with ⟨heq, _⟩ | ⟨c₀, hc₀, hgc₀, _⟩
  · exact (hneq heq).elim
  let Δ : ℝ := c₀.finish - c₀.start
  have hΔ : 0 < Δ := sub_pos.mpr c₀.ordered
  let c : SmoothCurvePiece I₄ (W.ι x₀) q := c₀.affineReparam Δ c₀.start hΔ
  have hc_start : c.start = 0 := by
    change (c₀.start - c₀.start) / Δ = 0
    simp
  have hc_finish : c.finish = 1 := by
    change (c₀.finish - c₀.start) / Δ = 1
    exact div_self hΔ.ne'
  have hc_fc : c.IsFutureCausal T := c₀.affineReparam_causal hc₀ Δ c₀.start hΔ
  have hc_geo : c.IsAffineGeodesic D := c₀.affineReparam_geodesic hgc₀ Δ c₀.start hΔ
  have hc_pt0 : c.properTime g = 0 := by
    have hnot_c : ¬ T.Chronological (W.ι x₀) q := fun hchr =>
      hq_not_chron ⟨W.ι x₀, ⟨x₀, rfl⟩, hchr⟩
    have hlen := chain_length_eq_zero_of_not_chronological D hcompat ht hs hgh hnot_c
      (c.asChain hc_fc)
    rwa [c.length_asChain hc_fc] at hlen
  have hc_null : ∀ s ∈ Icc (0 : ℝ) 1,
      g.form (c.curve s) (curveVelocity (I := I₄) c.curve s)
        (curveVelocity (I := I₄) c.curve s) = 0 := by
    have hspeed0 : c.properTimeSpeed g c.start = 0 := by
      have hlen := c.affine_length hcompat hc_geo
      rw [hc_pt0, hc_finish] at hlen
      have h1 : (1 - c.start) * c.properTimeSpeed g c.start = c.properTimeSpeed g c.start := by
        rw [hc_start]; ring
      rw [h1] at hlen
      exact hlen.symm
    have h0_mem : c.start ∈ Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
    have hle0 : g.form (c.curve c.start) (curveVelocity (I := I₄) c.curve c.start)
        (curveVelocity (I := I₄) c.curve c.start) ≤ 0 := (hc_fc c.start h0_mem).1.1
    have hsq0 : g.form (c.curve c.start) (curveVelocity (I := I₄) c.curve c.start)
        (curveVelocity (I := I₄) c.curve c.start) = 0 := by
      unfold SmoothCurvePiece.properTimeSpeed at hspeed0
      have hnn : 0 ≤ -g.form (c.curve c.start) (curveVelocity (I := I₄) c.curve c.start)
          (curveVelocity (I := I₄) c.curve c.start) := neg_nonneg.mpr hle0
      have hz := (Real.sqrt_eq_zero hnn).mp hspeed0
      linarith
    intro s hs_mem
    have hs' : s ∈ Icc c.start c.finish := by rwa [hc_start, hc_finish]
    rw [c.affine_energy hcompat hc_geo hs', hsq0]
  let ν₀ : TangentSpace I₄ (W.ι x₀) :=
    show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) c.curve 0 : V₄)
  have hν₀_normal : IsFutureNullNormal g T W.ι x₀ ν₀ :=
    surface_orthogonality_of_frontier_geodesic D hcompat ht hs W hq_not_chron
      c hc_start hc_finish hc_fc hc_geo hc_null
  let u₀ : TangentBundle I₄ M := TotalSpace.mk' V₄ (W.ι x₀) ν₀
  obtain ⟨a_c, b_c, ha_c, hb_c, hgeo_c⟩ := hc_geo
  rw [hc_start] at ha_c
  rw [hc_finish] at hb_c
  have hc0_eq : c.curve 0 = W.ι x₀ := by rw [← hc_start]; exact c.start_eq
  have hinit_c : tangentLift (E := V₄) c.curve 0 = u₀ :=
    TotalSpace.ext hc0_eq (heq_of_eq rfl)
  have hmax_ext := maximalGeodesic_maximal D hs u₀ isOpen_Ioo ordConnected_Ioo
    ⟨ha_c, lt_trans zero_lt_one hb_c⟩ hgeo_c hinit_c
  have hu₀_dom : u₀ ∈ exponentialDomain D hs :=
    hmax_ext.1 ⟨lt_trans ha_c zero_lt_one, hb_c⟩
  have hexp_eq : exponential D hs u₀ = q := by
    change maximalGeodesic D hs u₀ 1 = q
    rw [hmax_ext.2 ⟨lt_trans ha_c zero_lt_one, hb_c⟩, ← hc_finish]
    exact c.finish_eq
  refine ⟨x₀, ν₀, hν₀_normal, hu₀_dom, hexp_eq, ?_⟩
  intro s hs_mem
  rw [hmax_ext.2 ⟨ha_c.trans_le hs_mem.1, hs_mem.2.trans_lt hb_c⟩]
  rcases eq_or_lt_of_le hs_mem.2 with rfl | hs_lt1
  · rw [← hc_finish, c.finish_eq]
    exact hq_not_chron
  · rintro ⟨p_s, hp_s, hchr⟩
    have htail : T.CausalPiece (c.curve s) q := by
      let c_tail : SmoothCurvePiece I₄ (c.curve s) q :=
        { start := s
          finish := c.finish
          ordered := by rw [hc_finish]; exact hs_lt1
          curve := c.curve
          start_eq := rfl
          finish_eq := c.finish_eq
          smooth := fun u hu => c.smooth u ⟨(by rw [hc_start]; exact hs_mem.1 : c.start ≤ s).trans hu.1, hu.2⟩ }
      have hc_tail : c_tail.IsFutureCausal T := fun u hu =>
        hc_fc u ⟨(by rw [hc_start]; exact hs_mem.1 : c.start ≤ s).trans hu.1, hu.2⟩
      exact ⟨c_tail, hc_tail⟩
    exact hq_not_chron ⟨p_s, hp_s, hchr.trans_causal (Relation.ReflTransGen.single htail)⟩

/-! ### 4. Transversality to Incoming Null Sheets and Single-Hit Uniqueness -/

/-- Two nonzero future-null tangent vectors at `q ∈ M` that are not positive scalar multiples of one
another pair strictly negatively under `g.form q`. -/
theorem future_null_pair_neg_of_not_pos_smul
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (q : M)
    {u v : TangentSpace I₄ q}
    (hu_ne : u ≠ 0) (hu_fc : g.FutureCausalAt (T.field q) u) (hu_null : g.form q u u = 0)
    (hv_ne : v ≠ 0) (hv_fc : g.FutureCausalAt (T.field q) v) (hv_null : g.form q v v = 0)
    (hnot_smul : ∀ a : ℝ, 0 < a → (u : V₄) ≠ a • (v : V₄)) :
    g.form q u v < 0 := by
  have hle : g.form q u v ≤ 0 := g.future_pair_nonpos (T.timelike q) hu_fc hv_fc
  refine lt_of_le_of_ne hle ?_
  intro hpair0
  have ha_neg : g.form q (T.field q) u < 0 := lt_of_le_of_ne hu_fc.2 fun hz =>
    (ObserverFrame.positive_perpendicular g (T.timelike q) hu_ne hz).not_ge hu_fc.1
  have hb_neg : g.form q (T.field q) v < 0 := lt_of_le_of_ne hv_fc.2 fun hz =>
    (ObserverFrame.positive_perpendicular g (T.timelike q) hv_ne hz).not_ge hv_fc.1
  let a : ℝ := -g.form q (T.field q) u
  let b : ℝ := -g.form q (T.field q) v
  have ha_pos : 0 < a := neg_pos.mpr ha_neg
  have hb_pos : 0 < b := neg_pos.mpr hb_neg
  let z : TangentSpace I₄ q := b • u - a • v
  have hTz : g.form q (T.field q) z = 0 := by
    dsimp only [z, a, b]
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hzz : g.form q z z = 0 := by
    dsimp only [z]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hu_null, hv_null, hpair0, g.symmetric q v u]
    ring
  have hz0 : z = 0 := by
    by_contra hzne
    exact (ObserverFrame.positive_perpendicular g (T.timelike q) hzne hTz).ne' hzz
  have hbu : b • u = a • v := sub_eq_zero.mp hz0
  have hu_eq : (u : V₄) = (a / b) • (v : V₄) := by
    have h1 := congrArg (fun w : TangentSpace I₄ q => b⁻¹ • (w : V₄)) hbu
    change b⁻¹ • (b • (u : V₄)) = b⁻¹ • (a • (v : V₄)) at h1
    rw [smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul, smul_smul] at h1
    have hscalar : b⁻¹ * a = a / b := by rw [div_eq_inv_mul]
    rwa [hscalar] at h1
  exact hnot_smul (a / b) (div_pos ha_pos hb_pos) hu_eq

/-- Along a maximal affine geodesic starting from a nonzero future-null vector, every subsegment
`[a, b]` (`0 ≤ a < b`) is a future-causal affine null geodesic piece of proper time `0`. -/
lemma maximalGeodesic_future_null_piece
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {p₀ : M} {ν₀ : TangentSpace I₄ p₀}
    (hν_ne : ν₀ ≠ 0) (hν_fc : g.FutureCausalAt (T.field p₀) ν₀) (hν_null : g.form p₀ ν₀ ν₀ = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb_dom : b ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ p₀ ν₀)) {p_a p_b : M}
    (hpa : maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) a = p_a)
    (hpb : maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) b = p_b) :
    let u₀ := TotalSpace.mk' V₄ p₀ ν₀
    let γ := maximalGeodesic D hs u₀
    ∃ (c : SmoothCurvePiece I₄ p_a p_b),
      c.start = a ∧ c.finish = b ∧ c.curve = γ ∧
      c.IsFutureCausal T ∧ c.properTime g = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) b,
        curveVelocity (I := I₄) γ s ≠ 0 ∧
        g.FutureCausalAt (T.field (γ s)) (curveVelocity (I := I₄) γ s) ∧
        g.form (γ s) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) = 0 := by
  let u₀ := TotalSpace.mk' V₄ p₀ ν₀
  let γ := maximalGeodesic D hs u₀
  let J := geodesicTimeDomain D hs u₀
  have hoJ : IsOpen J := geodesicTimeDomain_open D hs u₀
  have hordJ : J.OrdConnected := geodesicTimeDomain_interval D hs u₀
  have h0J : (0 : ℝ) ∈ J := geodesicTimeDomain_zero D hs u₀
  have hgeoJ : IsGeodesicOn D γ J := (maximalGeodesic_spec D hs u₀).1
  have hIcc_J : Icc (0 : ℝ) b ⊆ J := hordJ.out h0J hb_dom
  have hγ_sm : ∀ s ∈ Icc (0 : ℝ) b, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s := fun s hs_mem =>
    hgeoJ.1.contMDiffAt (hoJ.mem_nhds (hIcc_J hs_mem))
  have hprops : ∀ s ∈ Icc (0 : ℝ) b,
      curveVelocity (I := I₄) γ s ≠ 0 ∧
      g.FutureCausalAt (T.field (γ s)) (curveVelocity (I := I₄) γ s) ∧
      g.form (γ s) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) = 0 := by
    intro s hs_mem
    have hfc := geodesic_future_causal D hs T hcompat u₀ hν_fc hν_ne (hIcc_J hs_mem)
    have hen := geodesic_energy D hs hcompat u₀ (hIcc_J hs_mem)
    exact ⟨hfc.2, hfc.1, hen.trans hν_null⟩
  let c : SmoothCurvePiece I₄ p_a p_b :=
    { start := a
      finish := b
      ordered := hab
      curve := γ
      start_eq := hpa
      finish_eq := hpb
      smooth := fun s hs_mem => hγ_sm s ⟨ha.trans hs_mem.1, hs_mem.2⟩ }
  have hc_fc : c.IsFutureCausal T := fun s hs_mem =>
    ⟨(hprops s ⟨ha.trans hs_mem.1, hs_mem.2⟩).2.1, (hprops s ⟨ha.trans hs_mem.1, hs_mem.2⟩).1⟩
  have hc_pt0 : c.properTime g = 0 := by
    change (∫ s in a..b, c.properTimeSpeed g s) = 0
    calc (∫ s in a..b, c.properTimeSpeed g s)
        = ∫ _ in a..b, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs_u
            rw [uIcc_of_le hab.le] at hs_u
            unfold SmoothCurvePiece.properTimeSpeed
            change Real.sqrt (-g.form (γ s) (curveVelocity (I := I₄) γ s)
              (curveVelocity (I := I₄) γ s)) = 0
            rw [(hprops s ⟨ha.trans hs_u.1, hs_u.2⟩).2.2, neg_zero, Real.sqrt_zero]
      _ = 0 := by simp
  exact ⟨c, rfl, rfl, rfl, hc_fc, hc_pt0, hprops⟩

/-- **Transversality of every future-null ray from `S` hitting `N`:** any future-directed null
geodesic starting at `p₀ ∈ S_set` that reaches `N.Φ (y, τ)` for `(y, τ) ∈ sheetDomain N.τ_end` at
positive affine parameter `s₀ > 0` hits strictly after `τ = 0` (`0 < τ`), has arrival velocity not
positively proportional to `N`'s generator velocity `K_{(y, τ)}`, and pairs strictly negatively
with `K_{(y, τ)}`. -/
theorem null_ray_transverse_to_sheet
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀)
    {p₀ : M} (hp₀ : p₀ ∈ S_set) {ν₀ : TangentSpace I₄ p₀}
    (hν_ne : ν₀ ≠ 0) (hν_fc : g.FutureCausalAt (T.field p₀) ν₀) (hν_null : g.form p₀ ν₀ ν₀ = 0)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_dom : s₀ ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ p₀ ν₀))
    {y : B₀} {τ : ℝ} (hdom : (y, τ) ∈ sheetDomain N.τ_end)
    (hhit : maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) s₀ = N.Φ (y, τ)) :
    let u₀ := TotalSpace.mk' V₄ p₀ ν₀
    let γ := maximalGeodesic D hs u₀
    let q := N.Φ (y, τ)
    let v_end : TangentSpace I₄ q :=
      show TangentSpace I₄ q from (curveVelocity (I := I₄) γ s₀ : V₄)
    let K_q : TangentSpace I₄ q :=
      curveVelocity (I := I₄) (fun τ' => N.Φ (y, τ')) τ
    0 < τ ∧
    (∀ a : ℝ, 0 < a → (v_end : V₄) ≠ a • (K_q : V₄)) ∧
    g.form q v_end K_q < 0 := by
  let u₀ := TotalSpace.mk' V₄ p₀ ν₀
  let γ := maximalGeodesic D hs u₀
  let q := N.Φ (y, τ)
  let v_end : TangentSpace I₄ q :=
    show TangentSpace I₄ q from (curveVelocity (I := I₄) γ s₀ : V₄)
  let K_q : TangentSpace I₄ q :=
    curveVelocity (I := I₄) (fun τ' => N.Φ (y, τ')) τ
  have hγ0 : γ 0 = p₀ :=
    congrArg (fun z : TangentBundle I₄ M => z.1) (maximalGeodesic_initial D hs u₀)
  obtain ⟨c_full, _, _, _, hc_fc, _, hγ_props⟩ :=
    maximalGeodesic_future_null_piece T D hcompat hs hν_ne hν_fc hν_null
      (le_refl 0) hs₀_pos hs₀_dom hγ0 hhit
  have hq_J : q ∈ T.causalFuture S_set :=
    ⟨p₀, hp₀, Relation.ReflTransGen.single ⟨c_full, hc_fc⟩⟩
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hdom.1 ?_
    intro h0
    exact N.start_outside y (h0 ▸ hq_J)
  have hnot_smul : ∀ a : ℝ, 0 < a → (v_end : V₄) ≠ a • (K_q : V₄) := by
    intro a ha_pos hprop
    let J₁ := geodesicTimeDomain D hs u₀
    have hoJ₁ : IsOpen J₁ := geodesicTimeDomain_open D hs u₀
    have hordJ₁ : J₁.OrdConnected := geodesicTimeDomain_interval D hs u₀
    have h0J₁ : (0 : ℝ) ∈ J₁ := geodesicTimeDomain_zero D hs u₀
    have hgeoJ₁ : IsGeodesicOn D γ J₁ := (maximalGeodesic_spec D hs u₀).1
    obtain ⟨δ₁, hδ₁_pos, hthick₁⟩ :=
      isCompact_Icc.exists_thickening_subset_open hoJ₁ (hordJ₁.out h0J₁ hs₀_dom)
    have hIoo₁ : Ioo (-δ₁) (s₀ + δ₁) ⊆ J₁ := by
      intro t ht; apply hthick₁; rw [Metric.mem_thickening_iff]
      by_cases ht0 : t < 0
      · exact ⟨0, ⟨le_rfl, hs₀_pos.le⟩, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1]⟩
      · by_cases hts : s₀ < t
        · exact ⟨s₀, ⟨hs₀_pos.le, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2]⟩
        · exact ⟨t, ⟨by linarith, by linarith⟩, by rw [dist_self]; exact hδ₁_pos⟩
    let γ₁ : ℝ → M := γ ∘ fun s => (-1) * s + s₀
    have hgeo₁ : IsGeodesicOn D γ₁ (Ioo (-δ₁) (s₀ + δ₁)) := by
      apply hgeoJ₁.affine_comp hoJ₁ isOpen_Ioo (-1) s₀
      intro s hs_mem; apply hIoo₁; exact ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
    have hγ₁_0 : γ₁ 0 = q := by
      change maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) ((-1) * (0 : ℝ) + s₀) = q
      rw [mul_zero, zero_add]
      exact hhit
    have hvel₁_0 : (curveVelocity (I := I₄) γ₁ 0 : V₄) = -(v_end : V₄) := by
      have hsm_s₀ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ ((-1) * (0 : ℝ) + s₀) := by
        simp only [mul_zero, zero_add]
        exact hgeoJ₁.1.contMDiffAt (hoJ₁.mem_nhds hs₀_dom)
      have hc := curveVelocity_affine_comp (E := V₄) (a := -1) (b := s₀) (t := 0)
        (hsm_s₀.mdifferentiableAt (by simp))
      have h0_arg : (-1 : ℝ) * 0 + s₀ = s₀ := by ring
      have hc_rhs := congrArg (fun u : ℝ => (-1 : ℝ) • (curveVelocity (I := I₄) γ u : V₄)) h0_arg
      have h_all := hc.trans hc_rhs
      simpa [γ₁, v_end, neg_one_smul] using h_all
    let J_N : Set ℝ := {r : ℝ | (y, r) ∈ N.U_sheet}
    have hoJ_N : IsOpen J_N := N.isOpen_U.preimage (continuous_const.prodMk continuous_id)
    have hIcc_N : Icc (0 : ℝ) τ ⊆ J_N := fun r hr =>
      N.domain_sub ⟨hr.1, hr.2.trans hdom.2⟩
    obtain ⟨δ₂, hδ₂_pos, hthick₂⟩ :=
      isCompact_Icc.exists_thickening_subset_open hoJ_N hIcc_N
    have hIoo_N : Ioo (-δ₂) (τ + δ₂) ⊆ J_N := by
      intro r hr; apply hthick₂; rw [Metric.mem_thickening_iff]
      by_cases hr0 : r < 0
      · exact ⟨0, ⟨le_rfl, hτ_pos.le⟩, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hr.1]⟩
      · by_cases hrτ : τ < r
        · exact ⟨τ, ⟨hτ_pos.le, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hr.2]⟩
        · exact ⟨r, ⟨by linarith, by linarith⟩, by rw [dist_self]; exact hδ₂_pos⟩
    let γ₂ : ℝ → M := (fun r => N.Φ (y, r)) ∘ fun s => (-a) * s + τ
    let L₂ : ℝ := τ / a
    have hL₂_pos : 0 < L₂ := div_pos hτ_pos ha_pos
    have hgeo₂ : IsGeodesicOn D γ₂ (Ioo (-δ₂ / a) (L₂ + δ₂ / a)) := by
      apply (N.null_geodesic y).affine_comp hoJ_N isOpen_Ioo (-a) τ
      intro s hs_mem
      apply hIoo_N
      have h1 : -δ₂ < a * s := by
        have := (div_lt_iff₀ ha_pos).mp hs_mem.1; linarith
      have h2 : a * s < τ + δ₂ := by
        have hlt : s < (τ + δ₂) / a := by
          convert hs_mem.2 using 1; dsimp [L₂]; ring
        have := (lt_div_iff₀ ha_pos).mp hlt; linarith
      exact ⟨by linarith, by linarith⟩
    have hγ₂_0 : γ₂ 0 = q := by dsimp [γ₂]; simp [q]
    have hvel₂_0 : (curveVelocity (I := I₄) γ₂ 0 : V₄) = -(v_end : V₄) := by
      have hsm_τ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun r => N.Φ (y, r)) ((-a) * (0 : ℝ) + τ) := by
        simp only [mul_zero, zero_add]
        exact (N.null_geodesic y).1.contMDiffAt (hoJ_N.mem_nhds (N.domain_sub hdom))
      have hc := curveVelocity_affine_comp (E := V₄) (a := -a) (b := τ) (t := 0)
        (hsm_τ.mdifferentiableAt (by simp))
      have h0_arg : (-a) * (0 : ℝ) + τ = τ := by ring
      have hc_rhs := congrArg (fun r : ℝ => (-a) • (curveVelocity (I := I₄) (fun r' => N.Φ (y, r')) r : V₄)) h0_arg
      have h_all : (curveVelocity (I := I₄) γ₂ 0 : V₄) = (-a) • (K_q : V₄) := hc.trans hc_rhs
      rw [h_all, hprop, neg_smul]
    let u_back : TangentBundle I₄ M := TotalSpace.mk' V₄ q (-v_end)
    have hinit₁ : tangentLift (E := V₄) γ₁ 0 = u_back :=
      TotalSpace.ext hγ₁_0 (heq_of_eq hvel₁_0)
    have hinit₂ : tangentLift (E := V₄) γ₂ 0 = u_back :=
      TotalSpace.ext hγ₂_0 (heq_of_eq hvel₂_0)
    have hm₁ := maximalGeodesic_maximal D hs u_back isOpen_Ioo ordConnected_Ioo
      ⟨by linarith, by linarith⟩ hgeo₁ hinit₁
    have hm₂ := maximalGeodesic_maximal D hs u_back isOpen_Ioo ordConnected_Ioo
      ⟨div_neg_of_neg_of_pos (by linarith) ha_pos,
       add_pos hL₂_pos (div_pos hδ₂_pos ha_pos)⟩ hgeo₂ hinit₂
    rcases le_or_gt s₀ L₂ with hle_L | hgt_L
    · have hs₀_in₁ : s₀ ∈ Ioo (-δ₁) (s₀ + δ₁) := ⟨by linarith, by linarith⟩
      have hs₀_in₂ : s₀ ∈ Ioo (-δ₂ / a) (L₂ + δ₂ / a) :=
        ⟨lt_trans (div_neg_of_neg_of_pos (by linarith) ha_pos) hs₀_pos,
         lt_of_le_of_lt hle_L (lt_add_of_pos_right L₂ (div_pos hδ₂_pos ha_pos))⟩
      have heq_s₀ : γ₁ s₀ = γ₂ s₀ := (hm₁.2 hs₀_in₁).symm.trans (hm₂.2 hs₀_in₂)
      have hγ₁_s₀ : γ₁ s₀ = p₀ := by dsimp [γ₁]; simp [hγ0]
      have hτ_rem : 0 ≤ τ - a * s₀ ∧ τ - a * s₀ ≤ N.τ_end y := by
        have h1 : a * s₀ ≤ τ := by
          have := (le_div_iff₀ ha_pos).mp hle_L; linarith
        exact ⟨by linarith, by nlinarith [ha_pos, hs₀_pos, hdom.2]⟩
      have hp₀_in_N : p₀ ∈ N.Φ '' sheetDomain N.τ_end := by
        refine ⟨(y, (-a) * s₀ + τ), ?_, ?_⟩
        · exact ⟨by linarith [hτ_rem.1], by linarith [hτ_rem.2]⟩
        · change γ₂ s₀ = p₀
          rw [← heq_s₀, hγ₁_s₀]
      exact Set.disjoint_left.mp N.disjoint_surface hp₀ hp₀_in_N
    · have hL₂_in₁ : L₂ ∈ Ioo (-δ₁) (s₀ + δ₁) :=
        ⟨by linarith, by linarith⟩
      have hL₂_in₂ : L₂ ∈ Ioo (-δ₂ / a) (L₂ + δ₂ / a) :=
        ⟨lt_trans (div_neg_of_neg_of_pos (by linarith) ha_pos) hL₂_pos,
         lt_add_of_pos_right L₂ (div_pos hδ₂_pos ha_pos)⟩
      have heq_L₂ : γ₁ L₂ = γ₂ L₂ := (hm₁.2 hL₂_in₁).symm.trans (hm₂.2 hL₂_in₂)
      have hγ₂_L₂ : γ₂ L₂ = N.Φ (y, 0) := by
        dsimp [γ₂, L₂]
        have : (-a) * (τ / a) + τ = 0 := by field_simp; ring
        rw [this]
      let s_mid : ℝ := s₀ - L₂
      have hs_mid_pos : 0 < s_mid := sub_pos.mpr hgt_L
      have hs_mid_dom : s_mid ∈ geodesicTimeDomain D hs u₀ :=
        hordJ₁.out h0J₁ hs₀_dom ⟨hs_mid_pos.le, by dsimp [s_mid]; linarith⟩
      have hγ_mid : γ s_mid = N.Φ (y, 0) := by
        have : γ s_mid = γ₁ L₂ := by dsimp [γ₁, s_mid]; ring_nf
        rw [this, heq_L₂, hγ₂_L₂]
      obtain ⟨c_mid, _, _, _, hc_mid_fc, _, _⟩ :=
        maximalGeodesic_future_null_piece T D hcompat hs hν_ne hν_fc hν_null
          (le_refl 0) hs_mid_pos hs_mid_dom hγ0 hγ_mid
      have hstart_J : N.Φ (y, 0) ∈ T.causalFuture S_set :=
        ⟨p₀, hp₀, Relation.ReflTransGen.single ⟨c_mid, hc_mid_fc⟩⟩
      exact N.start_outside y hstart_J
  have hγ_s₀ := hγ_props s₀ ⟨hs₀_pos.le, le_rfl⟩
  have hv_ne : v_end ≠ 0 := by
    intro h0
    apply hγ_s₀.1
    change (curveVelocity (I := I₄) γ s₀ : V₄) = 0
    exact congrArg (fun z : TangentSpace I₄ q => (z : V₄)) h0
  have hv_fc : g.FutureCausalAt (T.field q) v_end := by
    have hfc := hγ_s₀.2.1
    revert hfc
    rw [hhit]
    exact fun hfc => hfc
  have hv_null : g.form q v_end v_end = 0 := by
    have hn := hγ_s₀.2.2
    revert hn
    rw [hhit]
    exact fun hn => hn
  have hK_props := N.future_null_vel (y, τ) (N.domain_sub hdom)
  have hpair_neg : g.form q v_end K_q < 0 :=
    future_null_pair_neg_of_not_pos_smul g T q hv_ne hv_fc hv_null
      hK_props.1 hK_props.2.1 hK_props.2.2 hnot_smul
  exact ⟨hτ_pos, hnot_smul, hpair_neg⟩

/-- **Single-hit uniqueness along every future-null ray from `S`:** any future-directed null
geodesic starting at `p₀ ∈ S_set` intersects `N.Φ '' sheetDomain N.τ_end` at most once across all
positive affine parameters `s > 0`. -/
theorem single_hit_along_future_null_ray
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T)
    {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀)
    {p₀ : M} (hp₀ : p₀ ∈ S_set) {ν₀ : TangentSpace I₄ p₀}
    (hν_ne : ν₀ ≠ 0) (hν_fc : g.FutureCausalAt (T.field p₀) ν₀) (hν_null : g.form p₀ ν₀ ν₀ = 0)
    {s₁ s₂ : ℝ} (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂)
    (hs₁_dom : s₁ ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ p₀ ν₀))
    (hs₂_dom : s₂ ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ p₀ ν₀))
    {y₁ y₂ : B₀} {τ₁ τ₂ : ℝ}
    (hdom₁ : (y₁, τ₁) ∈ sheetDomain N.τ_end)
    (hdom₂ : (y₂, τ₂) ∈ sheetDomain N.τ_end)
    (hhit₁ : maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) s₁ = N.Φ (y₁, τ₁))
    (hhit₂ : maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) s₂ = N.Φ (y₂, τ₂)) :
    s₁ = s₂ ∧ y₁ = y₂ ∧ τ₁ = τ₂ := by
  let u₀ := TotalSpace.mk' V₄ p₀ ν₀
  let γ := maximalGeodesic D hs u₀
  have hlt_impossible : ∀ {a₁ a₂ : ℝ} {z₁ z₂ : B₀} {t₁ t₂ : ℝ},
      0 < a₁ → a₁ < a₂ →
      a₁ ∈ geodesicTimeDomain D hs u₀ → a₂ ∈ geodesicTimeDomain D hs u₀ →
      (z₁, t₁) ∈ sheetDomain N.τ_end → (z₂, t₂) ∈ sheetDomain N.τ_end →
      γ a₁ = N.Φ (z₁, t₁) → γ a₂ = N.Φ (z₂, t₂) → False := by
    intro a₁ a₂ z₁ z₂ t₁ t₂ ha₁_pos ha_lt ha₁_dom ha₂_dom hd₁ hd₂ hh₁ hh₂
    obtain ⟨ht₁_pos, hnot_smul, _⟩ :=
      null_ray_transverse_to_sheet T D hcompat hs N hp₀ hν_ne hν_fc hν_null
        ha₁_pos ha₁_dom hd₁ hh₁
    let r_pre : M := N.Φ (z₁, 0)
    let q₁ : M := N.Φ (z₁, t₁)
    let q₂ : M := N.Φ (z₂, t₂)
    have hr_pre_N : r_pre ∈ N.Φ '' sheetDomain N.τ_end :=
      ⟨(z₁, 0), ⟨le_rfl, hd₁.1.trans hd₁.2⟩, rfl⟩
    have hq₂_N : q₂ ∈ N.Φ '' sheetDomain N.τ_end :=
      ⟨(z₂, t₂), hd₂, rfl⟩
    have hnot_chron : ¬ T.Chronological r_pre q₂ :=
      N.achronal r_pre hr_pre_N q₂ hq₂_N
    have hc_N_sm : ∀ t ∈ Icc (0 : ℝ) t₁, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun r => N.Φ (z₁, r)) t := by
      intro t ht_mem
      have hU : (z₁, t) ∈ N.U_sheet := N.domain_sub ⟨ht_mem.1, ht_mem.2.trans hd₁.2⟩
      exact (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hU)).comp t
        (contMDiffAt_const.prodMk contMDiffAt_id)
    let c_N : SmoothCurvePiece I₄ r_pre q₁ :=
      { start := 0
        finish := t₁
        ordered := ht₁_pos
        curve := fun r => N.Φ (z₁, r)
        start_eq := rfl
        finish_eq := rfl
        smooth := hc_N_sm }
    have hc_N_fc : c_N.IsFutureCausal T := by
      intro t ht_mem
      have hU : (z₁, t) ∈ N.U_sheet := N.domain_sub ⟨ht_mem.1, ht_mem.2.trans hd₁.2⟩
      have hf := N.future_null_vel (z₁, t) hU
      exact ⟨hf.2.1, hf.1⟩
    have hc_N_pt0 : c_N.properTime g = 0 := by
      change (∫ t in (0 : ℝ)..t₁, c_N.properTimeSpeed g t) = 0
      calc (∫ t in (0 : ℝ)..t₁, c_N.properTimeSpeed g t)
          = ∫ _ in (0 : ℝ)..t₁, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht_u
              rw [uIcc_of_le ht₁_pos.le] at ht_u
              have hU : (z₁, t) ∈ N.U_sheet := N.domain_sub ⟨ht_u.1, ht_u.2.trans hd₁.2⟩
              unfold SmoothCurvePiece.properTimeSpeed
              change Real.sqrt (-g.form (N.Φ (z₁, t))
                (curveVelocity (I := I₄) (fun r => N.Φ (z₁, r)) t)
                (curveVelocity (I := I₄) (fun r => N.Φ (z₁, r)) t)) = 0
              rw [(N.future_null_vel (z₁, t) hU).2.2, neg_zero, Real.sqrt_zero]
        _ = 0 := by simp
    obtain ⟨e_raw, he_st, _, he_cur, he_fc, he_pt0, _⟩ :=
      maximalGeodesic_future_null_piece T D hcompat hs hν_ne hν_fc hν_null
        ha₁_pos.le ha_lt ha₂_dom hh₁ hh₂
    have hmax_all : ∀ P : T.CausalChainWithin univ r_pre q₂,
        P.length ≤ c_N.properTime g + e_raw.properTime g := by
      intro P
      rw [chain_length_eq_zero_of_not_chronological D hcompat ht hs hgh hnot_chron P,
        hc_N_pt0, he_pt0, add_zero]
    obtain ⟨s_pos, hs_pos, hjunc⟩ :=
      maximizing_junction_tangents hs hcompat ht c_N e_raw hc_N_fc he_fc hmax_all
    have h_el : (curveVelocity (I := I₄) e_raw.curve e_raw.start : V₄) =
        (curveVelocity (I := I₄) γ a₁ : V₄) := by
      rw [he_cur]
      exact congrArg (fun u : ℝ => (curveVelocity (I := I₄) γ u : V₄)) he_st
    have hprop : (curveVelocity (I := I₄) γ a₁ : V₄) =
        s_pos • (curveVelocity (I := I₄) (fun r => N.Φ (z₁, r)) t₁ : V₄) :=
      h_el.symm.trans hjunc
    exact hnot_smul s_pos hs_pos hprop
  have hs_eq : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · exact (hlt_impossible hs₁_pos hlt hs₁_dom hs₂_dom hdom₁ hdom₂ hhit₁ hhit₂).elim
    · exact heq
    · exact (hlt_impossible hs₂_pos hgt hs₂_dom hs₁_dom hdom₂ hdom₁ hhit₂ hhit₁).elim
  have hΦ_eq : N.Φ (y₁, τ₁) = N.Φ (y₂, τ₂) := by
    rw [← hhit₁, ← hhit₂, hs_eq]
  have hinj := N.isEmbedding_Φ.injective
    (a₁ := ⟨(y₁, τ₁), N.domain_sub hdom₁⟩)
    (a₂ := ⟨(y₂, τ₂), N.domain_sub hdom₂⟩) hΦ_eq
  have hpair_eq : (y₁, τ₁) = (y₂, τ₂) := Subtype.ext_iff.mp hinj
  exact ⟨hs_eq, Prod.ext_iff.mp hpair_eq |>.1, Prod.ext_iff.mp hpair_eq |>.2⟩

end TruthMines.Results.TrappedSurfaceVisibility
