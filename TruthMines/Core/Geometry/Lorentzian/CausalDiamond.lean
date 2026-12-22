module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Causal cone estimates and endpoints in coordinate diamonds

The time covector of a spacelike slice bounds the full oriented closed causal cone in
a neighborhood (compactness of the unit sphere). Integrating Banach-space
speed bounds and using the positive boundary margin shows that an inextendible
timelike curve in a small coordinate diamond crosses its zero-time section
once. Neither a globally compact hypersurface nor a fixed collar size is used.
See Bär, Ginoux and Pfäffle, *Wave Equations on Lorentzian Manifolds and
Quantization*, Appendix A, Lemma A.5.6. The native manifold application is a
separate theorem.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.CausalDiamond
noncomputable section
set_option autoImplicit false

variable {P E : Type*} [LinearOrder P] [Nonempty P] [NormedAddCommGroup E] [CompleteSpace E]

/-- With bounded coordinate propagation speed a causal curve confined to the
nonnegative-time half of a coordinate diamond has a past endpoint strictly
inside the same diamond. The positive boundary margin is taken at one point
of the curve, not from an assumed compact subdiamond containing its image. -/
theorem past_endpoint_of_nonnegative_time (t : P → ℝ) (x : P → E)
    (mon : Monotone t) (c r : ℝ) (center : E)
    (speed : ∀ a b : P, a ≤ b → ‖x b - x a‖ ≤ c * (t b - t a))
    (inside : ∀ s : P, ‖x s - center‖ + c * |t s| < r)
    (positive : ∀ s : P, 0 ≤ t s) :
    ∃ τ : ℝ, ∃ y : E, ‖y - center‖ + c * |τ| < r ∧
      Tendsto t atBot (𝓝 τ) ∧ Tendsto x atBot (𝓝 y) := by
  classical
  let τ := ⨅ s, t s
  have τp : 0 ≤ τ := le_ciInf positive
  have wt : BddBelow (range t) := ⟨0, by rintro _ ⟨s, rfl⟩; exact positive s⟩
  have ht : Tendsto t atBot (𝓝 τ) := tendsto_atBot_ciInf mon wt
  have bound (a b : P) : dist (x a) (x b) ≤ c * dist (t a) (t b) := by
    rcases le_total b a with ba|ab
    · simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (mon ba))] using speed b a ba
    · rw [dist_comm (x a), dist_comm (t a)]
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (mon ab))] using speed a b ab
  let L : Filter (P × P) := atBot ×ˢ atBot
  have td : Tendsto (fun z : P × P => dist (t z.1) (t z.2)) L (𝓝 0) := by
    simpa using (ht.comp tendsto_fst).dist (ht.comp tendsto_snd)
  have xd : Tendsto (fun z : P × P => dist (x z.1) (x z.2)) L (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun z => bound z.1 z.2)
      (by simpa using (tendsto_const_nhds (x := c)).mul td)
  have cx : Cauchy (Filter.map x atBot) :=
    cauchy_map_iff'.2 (tendsto_uniformity_iff_dist_tendsto_zero.2 xd)
  obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.1 cx
  have hsum : Tendsto (fun s : P => ‖x s - center‖ + c * t s) atBot
      (𝓝 (‖y - center‖ + c * τ)) :=
    (hy.sub tendsto_const_nhds).norm.add (tendsto_const_nhds.mul ht)
  let s₀ : P := Classical.choice inferInstance
  have stay : ∀ᶠ s in (atBot : Filter P),
      ‖x s - center‖ + c * t s ≤ ‖x s₀ - center‖ + c * t s₀ := by
    filter_upwards [eventually_le_atBot s₀] with s ss
    have sp := speed s s₀ ss
    have tr : ‖x s - center‖ ≤ ‖x s - x s₀‖ + ‖x s₀ - center‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x s) (x s₀) center
    rw [norm_sub_rev (x s) (x s₀)] at tr
    linarith
  have margin := (le_of_tendsto hsum stay).trans_lt (by
    simpa [abs_of_nonneg (positive s₀)] using inside s₀)
  exact ⟨τ, y, by simpa [abs_of_nonneg τp] using margin, ht, hy⟩


/-- Reversing parameter order gives the future counterpart without any
symmetry assumption on the spacetime metric. -/
theorem future_endpoint_of_nonpositive_time (t : P → ℝ) (x : P → E)
    (mon : Monotone t) (c r : ℝ) (center : E)
    (speed : ∀ a b : P, a ≤ b → ‖x b - x a‖ ≤ c * (t b - t a))
    (inside : ∀ s : P, ‖x s - center‖ + c * |t s| < r)
    (negative : ∀ s : P, t s ≤ 0) :
    ∃ τ : ℝ, ∃ y : E, ‖y - center‖ + c * |τ| < r ∧
      Tendsto t atTop (𝓝 τ) ∧ Tendsto x atTop (𝓝 y) := by
  let t' : Pᵒᵈ → ℝ := fun s => -t s
  let x' : Pᵒᵈ → E := fun s => x s
  have mon' : Monotone t' := fun a b h => neg_le_neg (mon h)
  have speed' (a b : Pᵒᵈ) (ab : a ≤ b) : ‖x' b - x' a‖ ≤ c * (t' b - t' a) := by
    change ‖x b - x a‖ ≤ c * (-t b - -t a)
    have e : -t b - -t a = t a - t b := by ring
    rw [e, norm_sub_rev]
    exact speed b a ab
  obtain ⟨τ, y, int, ht, hx⟩ := past_endpoint_of_nonnegative_time t' x' mon' c r center speed'
    (fun s => by simpa [t', x'] using inside s) (fun s => neg_nonneg.2 (negative s))
  refine ⟨-τ, y, by simpa only [abs_neg] using int, ?_, hx⟩
  change Tendsto (fun s : Pᵒᵈ => t s) atBot (𝓝 (-τ))
  simpa [t'] using ht.neg

/-- Every two-sided curve without an endpoint in the diamond crosses the
zero-time slice exactly once. The parameters may range over any nonempty
ordered interval; no uniform speed bound on other charts is asserted. -/
theorem inextendible_curve_hits_initial_slice (t : P → ℝ) (x : P → E)
    (mon : StrictMono t) (ivt : (range t).OrdConnected) (c r : ℝ)
    (center : E) (speed : ∀ a b : P, a ≤ b → ‖x b - x a‖ ≤ c * (t b - t a))
    (inside : ∀ s : P, ‖x s - center‖ + c * |t s| < r)
    (noPast : ∀ τ y, ‖y - center‖ + c * |τ| < r →
      Tendsto t atBot (𝓝 τ) → Tendsto x atBot (𝓝 y) → False)
    (noFuture : ∀ τ y, ‖y - center‖ + c * |τ| < r →
      Tendsto t atTop (𝓝 τ) → Tendsto x atTop (𝓝 y) → False) :
    ∃! s : P, t s = 0 := by
  classical
  by_cases hit : ∃ s : P, t s = 0
  · obtain ⟨s, hs⟩ := hit
    exact ⟨s, hs, fun z hz => mon.injective (hz.trans hs.symm)⟩
  · exfalso
    by_cases positive : ∀ s : P, 0 ≤ t s
    · obtain ⟨τ, y, int, ht, hx⟩ := past_endpoint_of_nonnegative_time t x mon.monotone c r center speed inside positive
      exact noPast τ y int ht hx
    · push Not at positive
      obtain ⟨a, ha⟩ := positive
      have neg : ∀ b : P, t b ≤ 0 := by
        intro b
        by_contra! hb
        exact hit (ivt.out (mem_range_self a) (mem_range_self b) ⟨ha.le, hb.le⟩)
      obtain ⟨τ, y, int, ht, hx⟩ := future_endpoint_of_nonpositive_time t x mon.monotone c r center speed inside neg
      exact noFuture τ y int ht hx


omit [CompleteSpace E] in
/-- Integrate the differential cone bound on a real parameter interval. The
time map itself need not be part of a coordinate parametrization chosen in
advance. -/
theorem integrate_coordinate_cone [NormedSpace ℝ E] (D : Set ℝ) (conv : Convex ℝ D)
    (t : ℝ → ℝ) (x : ℝ → E) (u : ℝ → ℝ) (v : ℝ → E) (c : ℝ)
    (dt : ∀ s ∈ D, HasDerivAt t (u s) s)
    (dx : ∀ s ∈ D, HasDerivAt x (v s) s)
    (future : ∀ s ∈ D, 0 < u s) (cone : ∀ s ∈ D, ‖v s‖ ≤ c * u s) :
    StrictMonoOn t D ∧
      ∀ a ∈ D, ∀ b ∈ D, a ≤ b → ‖x b - x a‖ ≤ c * (t b - t a) := by
  have strict : StrictMonoOn t D := strictMonoOn_of_deriv_pos conv
    (fun s hs => (dt s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dt s (interior_subset hs)).deriv.symm ▸ future s (interior_subset hs))
  have mono (z z' : ℝ → ℝ) (hz : ∀ s ∈ D, HasDerivAt z (z' s) s)
      (nonneg : ∀ s ∈ D, 0 ≤ z' s) : MonotoneOn z D :=
    monotoneOn_of_deriv_nonneg conv (fun s hs => (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hz s (interior_subset hs)).deriv.symm ▸ nonneg s (interior_subset hs))
  refine ⟨strict, ?_⟩
  intro a ha b hb ab
  obtain ⟨l,nl,ev⟩ := exists_dual_vector'' ℝ (x b - x a)
  have diff (s : ℝ) (hs : s ∈ D) : HasDerivAt (fun q => l (x q)) (l (v s)) s :=
    l.hasFDerivAt.comp_hasDerivAt s (dx s hs)
  have bnd (s : ℝ) (hs : s ∈ D) : l (v s) ≤ c * u s :=
    calc
      l (v s) ≤ ‖l (v s)‖ := Real.le_norm_self _
      _ ≤ ‖l‖ * ‖v s‖ := l.le_opNorm _
      _ ≤ 1 * ‖v s‖ := mul_le_mul_of_nonneg_right nl (norm_nonneg _)
      _ ≤ c * u s := by simpa using cone s hs
  have minus : MonotoneOn (fun s => c * t s - l (x s)) D :=
    mono _ (fun s => c * u s - l (v s))
      (fun s hs => ((dt s hs).const_mul c).sub (diff s hs))
      (fun s hs => sub_nonneg.2 (bnd s hs))
  have diffb := minus ha hb ab
  change l (x b - x a) = ‖x b - x a‖ at ev
  rw [map_sub] at ev
  dsimp at diffb
  rw [← ev, mul_sub]
  linarith only [diffb]

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [ProperSpace V]

/-- A covector positive on the normalized closed future cone at a point
gives a uniform, correctly oriented speed bound on all nearby future vectors. Compactness concerns only the unit sphere of one finite-dimensional
coordinate model, never the Cauchy surface or the spacetime. -/
theorem cone_speed_near_future
    (B : X → V →L[ℝ] V →L[ℝ] ℝ) (cont : Continuous B)
    (T : X → V) (ct : Continuous T) (l : V →L[ℝ] ℝ) (p : X)
    (pos : ∀ v : V, ‖v‖ = 1 → B p v v ≤ 0 → B p (T p) v ≤ 0 → 0 < l v) :
    ∃ U ∈ 𝓝 p, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ U, ∀ v : V, B q v v ≤ 0 → B q (T q) v ≤ 0 → ‖v‖ ≤ c * l v := by
  classical
  let K : Set V := Metric.sphere 0 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let bad : Set ((X × ℝ) × K) := {z | B z.1.1 (z.2 : V) (z.2 : V) ≤ 0 ∧ B z.1.1 (T z.1.1) (z.2 : V) ≤ 0 ∧ l (z.2 : V) ≤ z.1.2}
  have hvcont : Continuous (fun z : (X × ℝ) × K => (z.2 : V)) :=
    continuous_subtype_val.comp continuous_snd
  have hB : Continuous (fun z : (X × ℝ) × K => B z.1.1) :=
    cont.comp (continuous_fst.comp continuous_fst)
  have hcB : Continuous (fun z : (X × ℝ) × K => B z.1.1 (z.2 : V) (z.2 : V)) :=
    (hB.clm_apply hvcont).clm_apply hvcont
  have hcT : Continuous (fun z : (X × ℝ) × K => B z.1.1 (T z.1.1) (z.2 : V)) :=
    (hB.clm_apply (ct.comp (continuous_fst.comp continuous_fst))).clm_apply hvcont
  have hcl : Continuous (fun z : (X × ℝ) × K => l (z.2 : V)) := l.continuous.comp hvcont
  have closed : IsClosed bad := (isClosed_le hcB continuous_const).inter
    ((isClosed_le hcT continuous_const).inter (isClosed_le hcl (continuous_snd.comp continuous_fst)))
  have project : IsClosed (Prod.fst '' bad) := isClosedMap_fst_of_compactSpace _ closed
  have good : (p, (0 : ℝ)) ∉ Prod.fst '' bad := by
    rintro ⟨⟨⟨x, δ⟩, w⟩, hw, eq⟩
    obtain rfl : x = p := congrArg Prod.fst eq
    obtain rfl : δ = 0 := congrArg Prod.snd eq
    have nw : ‖(w : V)‖ = 1 := by simp [K]
    exact (pos _ nw hw.1 hw.2.1).not_ge hw.2.2
  obtain ⟨U, hU, Z, hT, product⟩ := mem_nhds_prod_iff.mp (project.isOpen_compl.mem_nhds good)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.1 hT
  let δ := r / 2
  have dp : 0 < δ := by dsimp [δ]; linarith
  have dr : δ < r := by dsimp [δ]; linarith
  have dT : δ ∈ Z := ball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos dp] using dr)
  refine ⟨U, hU, δ⁻¹, inv_pos.2 dp, ?_⟩
  intro q hq v hv hfuture
  by_cases zero : v = 0
  · simp [zero]
  have nv : 0 < ‖v‖ := norm_pos_iff.2 zero
  let a := ‖v‖⁻¹
  have ap : 0 < a := inv_pos.2 nv
  have normOne : ‖a • v‖ = 1 := by simp [a, norm_smul, nv.ne']
  let w : K := ⟨a • v, by simpa [K, Metric.mem_sphere, dist_zero_right] using normOne⟩
  have bw : B q (w : V) (w : V) ≤ 0 := by
    change B q (a • v) (a • v) ≤ 0
    simpa only [map_smul, smul_apply, smul_eq_mul] using
      (mul_nonpos_of_nonneg_of_nonpos ap.le (mul_nonpos_of_nonneg_of_nonpos ap.le hv))
  have ft : B q (T q) (w : V) ≤ 0 := by
    change B q (T q) (a • v) ≤ 0
    simpa only [map_smul, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ap.le hfuture
  have sep : δ < l (w : V) := by
    by_contra! contra
    exact product (show (q, δ) ∈ U ×ˢ Z from ⟨hq, dT⟩)
      ⟨((q, δ), w), (show ((q, δ), w) ∈ bad from ⟨bw,ft,contra⟩), rfl⟩
  have sep' : δ < ‖v‖⁻¹ * l v := by
    simpa only [w, map_smul, smul_eq_mul, a] using sep
  have mul : δ * ‖v‖ ≤ l v := by
    calc
      δ * ‖v‖ ≤ (‖v‖⁻¹ * l v) * ‖v‖ := mul_le_mul_of_nonneg_right sep'.le nv.le
      _ = l v := by field_simp
  calc
    ‖v‖ = δ⁻¹ * (δ * ‖v‖) := by field_simp
    _ ≤ δ⁻¹ * l v := mul_le_mul_of_nonneg_left mul (inv_nonneg.2 dp.le)

end
end TruthMines.Core.Geometry.Lorentzian.CausalDiamond
