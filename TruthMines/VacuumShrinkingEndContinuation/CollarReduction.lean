module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Thickening
public import TruthMines.VacuumShrinkingEndContinuation.Defs
public import TruthMines.VacuumShrinkingEndContinuation.BianchiStress
public import TruthMines.VacuumShrinkingEndContinuation.RankedBianchi
public import TruthMines.VacuumShrinkingEndContinuation.ChartPullback

/-!
# Vanishing-Collar Reduction from Null/Degenerate to Strictly Spacelike Lateral Boundaries

Stage I.1 of the shrinking 4D vacuum end continuation theorem, eliminating any uniform interior
domain margin or positive lower bound on lateral causal outflow:

Given an arbitrary admissible shrinking-cone window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ`
(`Λ ≥ 2`, `R > 0`) whose lateral cone `‖x‖ = -t` need only satisfy non-strict causal outflow
`d(t + ‖x‖)(V) ≥ 0` (permitting a null lateral boundary) and whose chart domain `W.chart.target`
is merely an open neighborhood of `D(R)` (whose available exterior collar radius `c(τ)` around
`t = -τ` may vanish arbitrarily fast as `τ ↓ 0`), we construct a smooth (`C^∞`) strictly
expanding slice-preserving rescaling

`Ψ(t, x) = spatialRescale4 α (t, x) = (t, (1 + w(-t) / (-t)) x)`

using a locally finite convex-exponent integral collar `w(τ) = ∫_0^τ exp(-A(s)) ds` such that:

1. `0 < w(τ) < c_n` and `K_n w(τ) < w'(τ) ≤ 1 / 4` on every dyadic time interval
   `τ ∈ [R 2^{-(n+1)}, R 2^{-n}]`, where `K_n` bounds the radial Lipschitz constant of the inward
   characteristic speed `σ(t, y) = (y / ‖y‖) · β + n √((y / ‖y‖)^T h⁻¹ (y / ‖y‖))`;
2. `Φ' = Φ ∘ Ψ` is an admissible shrinking-cone window at uniform geometric control scale `4 Λ`
   satisfying **pointwise strict causal lateral outflow** `d(t + ‖x‖)(V') > 0` for every
   future-directed causal vector `V'` at `‖x‖ = -t` (`StrictlyOutflowingWindow4`), forcing the
   rescaled lateral boundary to be strictly spacelike (`(g')⁻¹(ν, ν) < 0`) on every slice
   `-R ≤ t < 0`;
3. because `Ψ` preserves each constant-`t` slice (`|∇^{g'} T'|_{G'}(q) = |∇^g T|_G(Ψ(q))` by
   `observerDeformationNorm4_spatialRescale4_eq`), `H'(t) ≤ H(t) + 1` on `[-R, 0)`, which leaves
   `HasSmallLogDeformationAvg4 dev R · ε` valid at the **exact same** threshold `ε > 0`;
4. because `α(-t) > 1`, `Ψ⁻¹` maps `D(R)` into `D(R)` while preserving `t`, so uniform convergence
   of `Φ'` on `D(R)` as `t ↑ 0` immediately transfers to uniform convergence of `Φ` on `D(R)`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Strictly outflowing windows, ADM causal cones, and inward radial characteristic speed -/

/-- Admissible shrinking-cone window `Φ : D(R) → M` at geometric control scale `Λ` whose lateral
boundary `‖x‖ = -t` satisfies **strict** future-causal outflow `d(t + ‖x‖)(V) > 0` at every point
`-R ≤ t < 0` (making the lateral cone strictly spacelike on every compact strip `-R ≤ t ≤ -r < 0`,
without requiring any uniform positive lower bound as `t ↑ 0`). -/
structure StrictlyOutflowingWindow4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    extends ShrinkingVacuumEndWindow4 dev R Λ Φ where
  strict_lateral_outflow :
    ∀ q ∈ shrinkingCone4 R, ‖spatialPart4 q‖ = -q 0 →
      ∀ V : Fin 4 → ℝ,
        dotProduct V (((dev.pullbackMetric Φ) q).mulVec V) ≤ 0 →
        dev.pullbackTimePairing Φ q V < 0 →
        0 < V 0 + ∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * V (spatialIdx4 i)

/-- Unit spatial radial direction `(x / ‖x‖) ∈ ℝ³` at a spacetime point `p = (t, x)`. -/
def dirRadial4 (p : SpacetimePt4) : Fin 3 → ℝ :=
  fun i => spatialPart4 p i / ‖spatialPart4 p‖

/-- Outward lateral cone `1`-form `ν = dt + (x / ‖x‖) · dx` (`ν_0 = 1`, `ν_{i+1} = x^i / ‖x‖`). -/
def lateralConormal4 (p : SpacetimePt4) : Fin 4 → ℝ :=
  fun μ =>
    if hμ : μ = 0 then 1
    else dirRadial4 p ⟨μ.val - 1, by omega⟩

/-- Inward radial null characteristic speed
`σ(p) = (x / ‖x‖) · β(p) + n(p) √((x / ‖x‖)^T h(p)⁻¹ (x / ‖x‖))`
controlling causal motion across `{‖x‖ = const}` relative to `t`. -/
def inwardRadialSpeed4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  (∑ i : Fin 3, dirRadial4 p i * admShiftVec4 g4 p i) +
    admLapse4 g4 p *
      Real.sqrt (dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p)))

/-- Euclidean unit-norm identity `∑ i, (dirRadial4 p i)² = 1` whenever `spatialPart4 p ≠ 0`. -/
lemma sum_sq_dirRadial4 {p : SpacetimePt4} (hne : spatialPart4 p ≠ 0) :
    (∑ i : Fin 3, (dirRadial4 p i) ^ 2) = 1 ∧ dirRadial4 p ≠ 0 := by
  have hnorm_pos : 0 < ‖spatialPart4 p‖ := norm_pos_iff.mpr hne
  have hnorm_ne : ‖spatialPart4 p‖ ≠ 0 := hnorm_pos.ne'
  have hnorm_sq : (∑ i : Fin 3, (spatialPart4 p i) ^ 2) = ‖spatialPart4 p‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsum : (∑ i : Fin 3, (dirRadial4 p i) ^ 2) = 1 := by
    unfold dirRadial4
    calc (∑ i : Fin 3, (spatialPart4 p i / ‖spatialPart4 p‖) ^ 2)
        = (∑ i : Fin 3, (spatialPart4 p i) ^ 2) / ‖spatialPart4 p‖ ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
      _ = 1 := by rw [hnorm_sq]; exact div_self (pow_ne_zero 2 hnorm_ne)
  refine ⟨hsum, ?_⟩
  intro hzero
  have h0 : (∑ i : Fin 3, (dirRadial4 p i) ^ 2) = 0 := by simp [hzero]
  linarith

/-- Spatial rescaling by `α(-q 0) > 0` preserves `dirRadial4`. -/
lemma dirRadial4_spatialRescale4 {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα_pos : 0 < α (-q 0)) :
    dirRadial4 (spatialRescale4 α q) = dirRadial4 q := by
  ext i
  unfold dirRadial4
  rw [spatialPart4_spatialRescale4, norm_smul, Real.norm_of_nonneg hα_pos.le]
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (spatialPart4 q i) ‖spatialPart4 q‖ hα_pos.ne'

/-- Exact `3 + 1` ADM quadratic-form decomposition for any tangent vector `V : Fin 4 → ℝ`:
`V^T g V = -n² (V₀)² + (V_sp + V₀ β)^T h (V_sp + V₀ β)`. -/
lemma adm_quadForm_eq4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn : 0 ≤ admLapseSq4 g4 p) (V : Fin 4 → ℝ) :
    dotProduct V ((g4 p).mulVec V) =
      -(admLapse4 g4 p) ^ 2 * (V 0) ^ 2 +
        dotProduct (fun i : Fin 3 => V (spatialIdx4 i) + V 0 * admShiftVec4 g4 p i)
          ((admSpatialBlock4 g4 p).mulVec
            (fun i : Fin 3 => V (spatialIdx4 i) + V 0 * admShiftVec4 g4 p i)) := by
  obtain ⟨hg00, hg0i, hgab⟩ := adm_metric_reconstruction4 g4 p hsym hh hn
  have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have h01 := (hg0i 0).1; have h10 := (hg0i 0).2
  have h02 := (hg0i 1).1; have h20 := (hg0i 1).2
  have h03 := (hg0i 2).1; have h30 := (hg0i 2).2
  have hhsym : ∀ i j : Fin 3, admSpatialBlock4 g4 p i j = admSpatialBlock4 g4 p j i := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh.1 j) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] at hg00 h01 h10 h02 h20 h03 h30 ⊢
  rw [hs0, hs1, hs2, hg00, h01, h10, h02, h20, h03, h30, hgab 0 0, hgab 0 1, hgab 0 2, hgab 1 0, hgab 1 1, hgab 1 2, hgab 2 0, hgab 2 1, hgab 2 2, hhsym 1 0, hhsym 2 0, hhsym 2 1]
  ring

/-- A symmetric `3 × 3` real matrix satisfying `c * ‖v‖² ≤ v^T h v` with `c > 0` is `PosDef`. -/
lemma posDef_of_lower_bound3 {h : Matrix (Fin 3) (Fin 3) ℝ} (hsym : h.IsSymm)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Vec3,
      c * ‖v‖ ^ 2 ≤ dotProduct (fun i => v i) (h.mulVec (fun i => v i))) :
    h.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : h.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  refine ⟨hHerm, fun x hx => ?_⟩
  simp only [star_trivial]
  let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm x
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx
    exact (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective hv0
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  exact lt_of_lt_of_le (mul_pos hc hv_pos) (hlow v)

/-- For any positive-definite `3 × 3` real matrix `h` and nonzero `om : Fin 3 → ℝ`,
`0 < om^T h⁻¹ om` and `(om · w)² ≤ (om^T h⁻¹ om) * (w^T h w)` for all `w : Fin 3 → ℝ`. -/
lemma inv_quad_pos_and_cauchy3 {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef)
    {om : Fin 3 → ℝ} (hom : om ≠ 0) :
    0 < dotProduct om (h⁻¹.mulVec om) ∧
    ∀ w : Fin 3 → ℝ,
      (dotProduct om w) ^ 2 ≤
        dotProduct om (h⁻¹.mulVec om) * dotProduct w (h.mulVec w) := by
  have hsym : h.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hh.1
  have hdet : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hh_inv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hdet
  have hinv_sym : h⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
  let u : Fin 3 → ℝ := h⁻¹.mulVec om
  have hhu : h.mulVec u = om := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hh_inv, Matrix.one_mulVec]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hom
    rw [← hhu, hu0, Matrix.mulVec_zero]
  have hu_quad : dotProduct u (h.mulVec u) = dotProduct om (h⁻¹.mulVec om) := by
    rw [hhu, dotProduct_comm]
  have hA_pos : 0 < dotProduct om (h⁻¹.mulVec om) := by
    rw [← hu_quad]
    have hpos := hh.dotProduct_mulVec_pos hu_ne
    simpa [star_trivial] using hpos
  refine ⟨hA_pos, fun w => ?_⟩
  let A : ℝ := dotProduct om (h⁻¹.mulVec om)
  let B : ℝ := dotProduct om w
  let z : Fin 3 → ℝ := A • w - B • u
  have hz_nonneg : 0 ≤ dotProduct z (h.mulVec z) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact le_of_lt (by simpa [star_trivial] using hh.dotProduct_mulVec_pos hz)
  have hbilin_wu : dotProduct u (h.mulVec w) = B := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, hhu]
  have hexp : dotProduct z (h.mulVec z) = A * (A * dotProduct w (h.mulVec w) - B ^ 2) := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hhu, hbilin_wu, dotProduct_comm w om, dotProduct_comm u om]
    dsimp only [A, B]
    ring
  rw [hexp] at hz_nonneg
  nlinarith [hA_pos, hz_nonneg]

/-- **Future-Directed Causal Orientation Equivalence**:
At any point `p ∈ U` of an open compatible chart domain `U ⊆ e.target` (`Φ = e.symm` on `U`)
where `(admSpatialBlock4 (dev.pullbackMetric Φ) p).PosDef` and the unit slice-normal `T` is
future-directed (`dev.pullbackTimePairing Φ p (admObserverVec4 (dev.pullbackMetric Φ) p) < 0`),
every causal tangent vector `V` (`V^T g V ≤ 0`) satisfies
`dev.pullbackTimePairing Φ p V < 0 ↔ 0 < V 0`. -/
lemma futureCausal_pullbackTimePairing_neg_iff_zero_pos {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hh : (admSpatialBlock4 (dev.pullbackMetric Φ) p).PosDef)
    (hT_fut : dev.pullbackTimePairing Φ p (admObserverVec4 (dev.pullbackMetric Φ) p) < 0)
    {V : Fin 4 → ℝ}
    (hV_causal : dotProduct V (((dev.pullbackMetric Φ) p).mulVec V) ≤ 0) :
    dev.pullbackTimePairing Φ p V < 0 ↔ 0 < V 0 := by
  let g4 := dev.pullbackMetric Φ
  have hvac : SatisfiesEinsteinVacuum4 g4 U :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev he hU hU_sub hΦ
  have hlor : IsLorentzianMetric4 g4 U := hvac.lorentzian
  have hcg : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => g4 y α β) U :=
    fun α β => (contDiffOn_pullbackMetric_of_compatible dev he hU hU_sub hΦ α β).of_le (by simp)
  obtain ⟨_, hn_pos, _⟩ :=
    admLapse_pos_and_differentiableAt_admObserverVec4 hU hcg hlor hp hh.det_pos
  obtain ⟨hT_cov, hT_unit⟩ := admObserverCovec4_eq_and_unit g4 p (hlor.symm p hp) hh hn_pos
  obtain ⟨e₀, he₀, hΦp₀⟩ := dev.atlas.covers (Φ p)
  have hp_t : p ∈ e.target := hU_sub hp
  have he_symm_p : e.symm p ∈ e₀.source := by rw [← hΦ p hp]; exact hΦp₀
  have hmem₀ : e.symm ⁻¹' e₀.source ∩ e.target ∈ nhds p :=
    Filter.inter_mem
      ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hp_t)).eventually
        (e₀.open_source.mem_nhds he_symm_p))
      (e.open_target.mem_nhds hp_t)
  have hdiff₀ : DifferentiableAt ℝ (e₀ ∘ e.symm) p :=
    ((he.contDiff_to_atlas e₀ he₀).contDiffAt hmem₀).differentiableAt (by simp)
  let J₀ := jacMatrix4 (e₀ ∘ e.symm) p
  have hJ₀_unit : IsUnit J₀.det := by
    dsimp only [J₀]
    rw [jacMatrix4_det_eq_linearMap_det hdiff₀]
    exact isUnit_iff_ne_zero.mpr (he.orient_to_atlas e₀ he₀ p ⟨he_symm_p, hp_t⟩).ne'
  have hJ₀_mul : J₀ * J₀⁻¹ = 1 := Matrix.mul_nonsing_inv J₀ hJ₀_unit
  let y₀ := e₀ (e.symm p)
  have hy₀ : y₀ ∈ e₀.target := e₀.map_source he_symm_p
  let U_or : Fin 4 → ℝ := J₀⁻¹.mulVec (dev.timeVec e₀ y₀)
  have hJU_or : J₀.mulVec U_or = dev.timeVec e₀ y₀ := by
    dsimp only [U_or]
    rw [Matrix.mulVec_mulVec, hJ₀_mul, Matrix.one_mulVec]
  have hg4_p : g4 p = J₀ᵀ * dev.gChart e₀ y₀ * J₀ := by
    change dev.pullbackMetric Φ p = _
    rw [pullbackMetric_eq_chart_pullback dev he hU hU_sub hΦ hp he₀ hΦp₀,
        pullbackSym2Field4_eq_matrix_mul]
    rfl
  have hpair_eq : ∀ W : Fin 4 → ℝ,
      dev.pullbackTimePairing Φ p W = dotProduct W ((g4 p).mulVec U_or) := by
    intro W
    rw [pullbackTimePairing_eq_chart_pullback dev he hU hU_sub hΦ hp he₀ hΦp₀ W, hg4_p]
    have h1 : (J₀ᵀ * dev.gChart e₀ y₀ * J₀).mulVec U_or =
        J₀ᵀ.mulVec ((dev.gChart e₀ y₀).mulVec (dev.timeVec e₀ y₀)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJU_or]
    rw [h1]
    change dotProduct (J₀.mulVec W) ((dev.gChart e₀ y₀).mulVec (dev.timeVec e₀ y₀)) =
      dotProduct W (J₀ᵀ.mulVec ((dev.gChart e₀ y₀).mulVec (dev.timeVec e₀ y₀)))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have hU_timelike : dotProduct U_or ((g4 p).mulVec U_or) < 0 := by
    rw [hg4_p]
    have h1 : dotProduct U_or ((J₀ᵀ * dev.gChart e₀ y₀ * J₀).mulVec U_or) =
        dotProduct (J₀.mulVec U_or) ((dev.gChart e₀ y₀).mulVec (J₀.mulVec U_or)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, hJU_or]
    exact dev.timelike_timeVec e₀ he₀ y₀ hy₀
  obtain ⟨E, hE_unit, hE0, _, _, hEtgE, _⟩ :=
    exists_adaptedLorentzianFrame4 hlor hp hT_unit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  obtain ⟨c, hc_def⟩ : ∃ c : Fin 4 → ℝ, c = E⁻¹.mulVec U_or := ⟨_, rfl⟩
  have hUc : U_or = E.mulVec c := by
    rw [hc_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  obtain ⟨a, ha_def⟩ : ∃ a : Fin 4 → ℝ, a = E⁻¹.mulVec V := ⟨_, rfl⟩
  have hVa : V = E.mulVec a := by
    rw [ha_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hT_frame : admObserverVec4 g4 p = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hbilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    intro x y
    have h1 : dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        dotProduct x ((Eᵀ * g4 p * E).mulVec y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have hc_quad : -(c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 < 0 := by
    have h1 := hU_timelike; rw [hUc, hbilin c c] at h1; linarith
  have hc0_pos : 0 < c 0 := by
    have h1 := hT_fut
    rw [hpair_eq (admObserverVec4 g4 p), hT_frame, hUc, hbilin] at h1
    simp at h1
    linarith
  have ha_quad : -(a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 ≤ 0 := by
    have h1 := hV_causal; rw [hVa, hbilin a a] at h1; linarith
  have ha0_eq : a 0 = admLapse4 g4 p * V 0 := by
    have h1 : dotProduct V ((g4 p).mulVec (admObserverVec4 g4 p)) = - a 0 := by
      rw [hVa, hT_frame, hbilin]; simp
    have h2 : dotProduct V ((g4 p).mulVec (admObserverVec4 g4 p)) = - admLapse4 g4 p * V 0 := by
      change dotProduct V (admObserverCovec4 g4 p) = _
      unfold dotProduct
      rw [Fin.sum_univ_four, hT_cov 0, hT_cov 1, hT_cov 2, hT_cov 3]
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      simp only [↓reduceIte, h10, h20, h30]
      ring
    linarith
  have hpair_V : dev.pullbackTimePairing Φ p V =
      -(a 0 * c 0) + (a 1 * c 1 + a 2 * c 2 + a 3 * c 3) := by
    rw [hpair_eq V, hVa, hUc, hbilin]; ring
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = a 1 * c 1 + a 2 * c 2 + a 3 * c 3 := ⟨_, rfl⟩
  rw [← hS_def] at hpair_V
  have hS_sq : S ^ 2 ≤ ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) := by
    have hlag :
        ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) - S ^ 2 =
        (a 1 * c 2 - a 2 * c 1) ^ 2 + (a 1 * c 3 - a 3 * c 1) ^ 2 +
          (a 2 * c 3 - a 3 * c 2) ^ 2 := by rw [hS_def]; ring
    have hpos : 0 ≤ (a 1 * c 2 - a 2 * c 1) ^ 2 + (a 1 * c 3 - a 3 * c 1) ^ 2 +
        (a 2 * c 3 - a 3 * c 2) ^ 2 := by positivity
    linarith
  constructor
  · intro hneg
    rw [hpair_V] at hneg
    have ha0_pos : 0 < a 0 := by
      by_contra hle
      have ha0_nonpos : a 0 ≤ 0 := le_of_not_gt hle
      have hS_ge : a 0 * c 0 ≤ S := by
        have h1 : S ^ 2 ≤ ((-a 0) * c 0) ^ 2 := by
          calc S ^ 2
              ≤ ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) := hS_sq
            _ ≤ (a 0) ^ 2 * (c 0) ^ 2 :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (sq_nonneg _)
            _ = ((-a 0) * c 0) ^ 2 := by ring
        have hprod_nonneg : 0 ≤ (-a 0) * c 0 := mul_nonneg (by linarith) hc0_pos.le
        nlinarith [sq_nonneg ((-a 0) * c 0 + S)]
      linarith
    rw [ha0_eq] at ha0_pos
    exact (mul_pos_iff_of_pos_left hn_pos).mp ha0_pos
  · intro hV0_pos
    have ha0_pos : 0 < a 0 := by rw [ha0_eq]; exact mul_pos hn_pos hV0_pos
    have hS_lt : S ^ 2 < (a 0 * c 0) ^ 2 := by
      calc S ^ 2
          ≤ ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) := hS_sq
        _ ≤ (a 0) ^ 2 * ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (a 0) ^ 2 * (c 0) ^ 2 :=
            mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos ha0_pos)
        _ = (a 0 * c 0) ^ 2 := by ring
    have hprod_pos : 0 < a 0 * c 0 := mul_pos ha0_pos hc0_pos
    have hS_lt_lin : S < a 0 * c 0 := by
      by_contra hge
      have hge' : a 0 * c 0 ≤ S := le_of_not_gt hge
      have : (a 0 * c 0) ^ 2 ≤ S ^ 2 := by nlinarith
      linarith
    rw [hpair_V]
    linarith

/-- At every lateral boundary point `p₀ ∈ D(R)` (`‖spatialPart4 p₀‖ = -p₀ 0`) of any admissible
window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ`, the inward radial characteristic speed satisfies
`inwardRadialSpeed4 (dev.pullbackMetric Φ) p₀ ≤ 1`. -/
lemma inwardRadialSpeed4_le_one_on_lateral {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {p₀ : SpacetimePt4} (hp₀ : p₀ ∈ shrinkingCone4 R)
    (hlat : ‖spatialPart4 p₀‖ = -p₀ 0) :
    inwardRadialSpeed4 (dev.pullbackMetric Φ) p₀ ≤ 1 := by
  let g4 := dev.pullbackMetric Φ
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hp₀_U : p₀ ∈ W.chart.target := W.cone_subset_target hp₀
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hcg : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => g4 y α β) W.chart.target :=
    fun α β => (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target α β).of_le (by simp)
  have hh_pos : (admSpatialBlock4 g4 p₀).PosDef := W.spatial_posDef p₀ hp₀
  obtain ⟨hsq_pos, hn_pos, _⟩ :=
    admLapse_pos_and_differentiableAt_admObserverVec4 hU_open hcg hvac.lorentzian
      hp₀_U hh_pos.det_pos
  have hsp_ne : spatialPart4 p₀ ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hlat]
    linarith [hp₀.2.1]
  obtain ⟨_, hom_ne⟩ := sum_sq_dirRadial4 hsp_ne
  let h := admSpatialBlock4 g4 p₀
  let om := dirRadial4 p₀
  obtain ⟨hA_pos, _⟩ := inv_quad_pos_and_cauchy3 (h := h) hh_pos hom_ne
  let s : ℝ := Real.sqrt (dotProduct om (h⁻¹.mulVec om))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hA_pos
  have hs_sq : s ^ 2 = dotProduct om (h⁻¹.mulVec om) := Real.sq_sqrt hA_pos.le
  let V_in : Fin 4 → ℝ := fun μ =>
    if hμ : μ = 0 then 1
    else - admShiftVec4 g4 p₀ ⟨μ.val - 1, by omega⟩ -
      admLapse4 g4 p₀ * s⁻¹ * (h⁻¹.mulVec om ⟨μ.val - 1, by omega⟩)
  have hVin0 : V_in 0 = 1 := rfl
  have hVini : ∀ i : Fin 3,
      V_in (spatialIdx4 i) =
        - admShiftVec4 g4 p₀ i - admLapse4 g4 p₀ * s⁻¹ * (h⁻¹.mulVec om i) := by
    intro i
    have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
    have hi_idx : (⟨(spatialIdx4 i).val - 1, by omega⟩ : Fin 3) = i := by
      ext; simp [spatialIdx4]
    simp [V_in, hne, hi_idx]
  have hnull : dotProduct V_in ((g4 p₀).mulVec V_in) = 0 := by
    rw [adm_quadForm_eq4 g4 p₀ (hvac.lorentzian.symm p₀ hp₀_U) hh_pos hsq_pos.le V_in, hVin0]
    have hw_eq : (fun i : Fin 3 => V_in (spatialIdx4 i) + 1 * admShiftVec4 g4 p₀ i) =
        (-(admLapse4 g4 p₀ * s⁻¹)) • (h⁻¹.mulVec om) := by
      ext i
      rw [hVini i]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hw_eq, Matrix.mulVec_smul]
    have hh_inv : h * h⁻¹ = 1 :=
      Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh_pos.det_pos.ne')
    have hhmul : h.mulVec (h⁻¹.mulVec om) = om := by
      rw [Matrix.mulVec_mulVec, hh_inv, Matrix.one_mulVec]
    change -(admLapse4 g4 p₀) ^ 2 * 1 ^ 2 +
      dotProduct ((-(admLapse4 g4 p₀ * s⁻¹)) • (h⁻¹.mulVec om))
        ((-(admLapse4 g4 p₀ * s⁻¹)) • (h.mulVec (h⁻¹.mulVec om))) = 0
    rw [hhmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm,
        ← hs_sq]
    field_simp [hs_pos.ne']
    ring
  have hfut : dev.pullbackTimePairing Φ p₀ V_in < 0 :=
    (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target hp₀_U hh_pos
      (W.t_future_increasing p₀ hp₀) (le_of_eq hnull)).mpr (by rw [hVin0]; norm_num)
  have hout := W.lateral_outflow p₀ hp₀ hlat V_in (le_of_eq hnull) hfut
  have hexp :
      V_in 0 + (∑ i : Fin 3, ((spatialPart4 p₀ i) / ‖spatialPart4 p₀‖) * V_in (spatialIdx4 i)) =
        1 - inwardRadialSpeed4 g4 p₀ := by
    rw [hVin0]
    simp_rw [hVini]
    change 1 + (∑ i : Fin 3, om i * (- admShiftVec4 g4 p₀ i - admLapse4 g4 p₀ * s⁻¹ * (h⁻¹.mulVec om i))) =
      1 - ((∑ i : Fin 3, om i * admShiftVec4 g4 p₀ i) + admLapse4 g4 p₀ * s)
    have hsum_split :
        (∑ i : Fin 3, om i * (- admShiftVec4 g4 p₀ i - admLapse4 g4 p₀ * s⁻¹ * (h⁻¹.mulVec om i))) =
        - (∑ i : Fin 3, om i * admShiftVec4 g4 p₀ i) -
          admLapse4 g4 p₀ * s⁻¹ * dotProduct om (h⁻¹.mulVec om) := by
      unfold dotProduct
      simp only [Fin.sum_univ_three]
      ring
    rw [hsum_split, ← hs_sq]
    field_simp [hs_pos.ne']
    ring
  rw [hexp] at hout
  linarith

/-- For a `StrictlyOutflowingWindow4`, at every lateral boundary point `q ∈ D(R)` (`‖x‖ = -q 0`),
`inwardRadialSpeed4 (dev.pullbackMetric Φ) q < 1` and the outward lateral conormal
`ν = lateralConormal4 q` is strictly future-timelike (`g⁻¹(ν, ν) < 0` and `0 < T · ν`, so the
lateral hypersurface `t + ‖x‖ = 0` is strictly spacelike). -/
lemma inwardRadialSpeed4_lt_one_and_conormal_timelike_of_strict {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    {q : SpacetimePt4} (hq : q ∈ shrinkingCone4 R)
    (hlat : ‖spatialPart4 q‖ = -q 0) :
    let g4 := dev.pullbackMetric Φ
    let ν := lateralConormal4 q
    inwardRadialSpeed4 g4 q < 1 ∧
    (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * ν α * ν β) < 0 ∧
    0 < ∑ α : Fin 4, admObserverVec4 g4 q α * ν α := by
  intro g4 ν
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hq_U : q ∈ W.chart.target := W.cone_subset_target hq
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hcg : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => g4 y α β) W.chart.target :=
    fun α β => (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target α β).of_le (by simp)
  have hh_pos : (admSpatialBlock4 g4 q).PosDef := W.spatial_posDef q hq
  obtain ⟨hsq_pos, hn_pos, _⟩ :=
    admLapse_pos_and_differentiableAt_admObserverVec4 hU_open hcg hvac.lorentzian
      hq_U hh_pos.det_pos
  have hsp_ne : spatialPart4 q ≠ 0 := by
    apply norm_pos_iff.mp; rw [hlat]; linarith [hq.2.1]
  obtain ⟨_, hom_ne⟩ := sum_sq_dirRadial4 hsp_ne
  let h := admSpatialBlock4 g4 q
  let om := dirRadial4 q
  obtain ⟨hA_pos, _⟩ := inv_quad_pos_and_cauchy3 (h := h) hh_pos hom_ne
  let s : ℝ := Real.sqrt (dotProduct om (h⁻¹.mulVec om))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hA_pos
  have hs_sq : s ^ 2 = dotProduct om (h⁻¹.mulVec om) := Real.sq_sqrt hA_pos.le
  let V_in : Fin 4 → ℝ := fun μ =>
    if hμ : μ = 0 then 1
    else - admShiftVec4 g4 q ⟨μ.val - 1, by omega⟩ -
      admLapse4 g4 q * s⁻¹ * (h⁻¹.mulVec om ⟨μ.val - 1, by omega⟩)
  have hVin0 : V_in 0 = 1 := rfl
  have hVini : ∀ i : Fin 3,
      V_in (spatialIdx4 i) =
        - admShiftVec4 g4 q i - admLapse4 g4 q * s⁻¹ * (h⁻¹.mulVec om i) := by
    intro i
    have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
    have hi_idx : (⟨(spatialIdx4 i).val - 1, by omega⟩ : Fin 3) = i := by
      ext; simp [spatialIdx4]
    simp [V_in, hne, hi_idx]
  have hh_inv : h * h⁻¹ = 1 :=
    Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh_pos.det_pos.ne')
  have hhmul : h.mulVec (h⁻¹.mulVec om) = om := by
    rw [Matrix.mulVec_mulVec, hh_inv, Matrix.one_mulVec]
  have hnull : dotProduct V_in ((g4 q).mulVec V_in) = 0 := by
    rw [adm_quadForm_eq4 g4 q (hvac.lorentzian.symm q hq_U) hh_pos hsq_pos.le V_in, hVin0]
    have hw_eq : (fun i : Fin 3 => V_in (spatialIdx4 i) + 1 * admShiftVec4 g4 q i) =
        (-(admLapse4 g4 q * s⁻¹)) • (h⁻¹.mulVec om) := by
      ext i; rw [hVini i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hw_eq, Matrix.mulVec_smul]
    change -(admLapse4 g4 q) ^ 2 * 1 ^ 2 +
      dotProduct ((-(admLapse4 g4 q * s⁻¹)) • (h⁻¹.mulVec om))
        ((-(admLapse4 g4 q * s⁻¹)) • (h.mulVec (h⁻¹.mulVec om))) = 0
    rw [hhmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm,
        ← hs_sq]
    field_simp [hs_pos.ne']
    ring
  have hfut : dev.pullbackTimePairing Φ q V_in < 0 :=
    (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target hq_U hh_pos
      (W.t_future_increasing q hq) (le_of_eq hnull)).mpr (by rw [hVin0]; norm_num)
  have hstrict := W.strict_lateral_outflow q hq hlat V_in (le_of_eq hnull) hfut
  have hexp :
      V_in 0 + (∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * V_in (spatialIdx4 i)) =
        1 - inwardRadialSpeed4 g4 q := by
    rw [hVin0]
    simp_rw [hVini]
    change 1 + (∑ i : Fin 3, om i * (- admShiftVec4 g4 q i - admLapse4 g4 q * s⁻¹ * (h⁻¹.mulVec om i))) =
      1 - ((∑ i : Fin 3, om i * admShiftVec4 g4 q i) + admLapse4 g4 q * s)
    have hsum_split :
        (∑ i : Fin 3, om i * (- admShiftVec4 g4 q i - admLapse4 g4 q * s⁻¹ * (h⁻¹.mulVec om i))) =
        - (∑ i : Fin 3, om i * admShiftVec4 g4 q i) -
          admLapse4 g4 q * s⁻¹ * dotProduct om (h⁻¹.mulVec om) := by
      unfold dotProduct; simp only [Fin.sum_univ_three]; ring
    rw [hsum_split, ← hs_sq]
    field_simp [hs_pos.ne']
    ring
  rw [hexp] at hstrict
  have hσ_lt : inwardRadialSpeed4 g4 q < 1 := by linarith
  -- Compute `(g4 q)⁻¹` applied to `ν` via the explicit raised vector `V_ν` satisfying `g4 *ᵥ V_ν = ν`.
  let a : ℝ := 1 - ∑ i : Fin 3, om i * admShiftVec4 g4 q i
  have ha_gt_ns : admLapse4 g4 q * s < a := by
    dsimp only [a]
    have hσ_def : inwardRadialSpeed4 g4 q =
        (∑ i : Fin 3, om i * admShiftVec4 g4 q i) + admLapse4 g4 q * s := rfl
    linarith
  have hns_pos : 0 < admLapse4 g4 q * s := mul_pos hn_pos hs_pos
  have ha_pos : 0 < a := lt_trans hns_pos ha_gt_ns
  have hTν : (∑ α : Fin 4, admObserverVec4 g4 q α * ν α) = (admLapse4 g4 q)⁻¹ * a := by
    have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    rw [Fin.sum_univ_four, hs1, hs2, hs3]
    dsimp only [admObserverVec4, ν, lateralConormal4, spatialIdx4, a]
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  have hTν_pos : 0 < ∑ α : Fin 4, admObserverVec4 g4 q α * ν α := by
    rw [hTν]
    exact mul_pos (inv_pos.mpr hn_pos) ha_pos
  -- Raise `ν`: let `V_ν := - (a / n) T + (0, h⁻¹ om)`. Notice `g(V_ν) = a dt + (0 + ...) = ν`?
  -- Check: `V_ν 0 = - a / n²`, `V_ν (i+1) = (a / n²) β_i + (h⁻¹ om)_i`, so `V_{ν,sp} + V_ν 0 β = h⁻¹ om`!
  let V_ν : Fin 4 → ℝ := fun μ =>
    if hμ : μ = 0 then - a * ((admLapse4 g4 q) ^ 2)⁻¹
    else a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q ⟨μ.val - 1, by omega⟩ +
      h⁻¹.mulVec om ⟨μ.val - 1, by omega⟩
  have hgVν : (g4 q).mulVec V_ν = ν := by
    obtain ⟨hg00, hg0i, hgab⟩ := adm_metric_reconstruction4 g4 q
      (hvac.lorentzian.symm q hq_U) hh_pos hsq_pos.le
    have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    have hV0 : V_ν 0 = - a * ((admLapse4 g4 q) ^ 2)⁻¹ := rfl
    have hVi : ∀ i : Fin 3,
        V_ν (spatialIdx4 i) =
          a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q i + h⁻¹.mulVec om i := by
      intro i
      have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
      have hi_idx : (⟨(spatialIdx4 i).val - 1, by omega⟩ : Fin 3) = i := by
        ext; simp [spatialIdx4]
      simp [V_ν, hne, hi_idx]
    have hsym_h : h.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hh_pos.1
    have hβ_om : dotProduct (fun j => admShiftVec4 g4 q j) (h.mulVec (h⁻¹.mulVec om)) =
        ∑ i : Fin 3, om i * admShiftVec4 g4 q i := by
      rw [hhmul]
      unfold dotProduct; simp only [Fin.sum_univ_three]; ring
    ext μ
    by_cases hμ : μ = 0
    · subst hμ
      have hlhs : (g4 q).mulVec V_ν 0 =
          g4 q 0 0 * V_ν 0 + g4 q 0 (spatialIdx4 0) * V_ν (spatialIdx4 0) +
          g4 q 0 (spatialIdx4 1) * V_ν (spatialIdx4 1) +
          g4 q 0 (spatialIdx4 2) * V_ν (spatialIdx4 2) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hs0, hs1, hs2]
      rw [hlhs, hg00, (hg0i 0).1, (hg0i 1).1, (hg0i 2).1, hV0, hVi 0, hVi 1, hVi 2]
      have h1 :
          (h.mulVec (fun j => admShiftVec4 g4 q j) 0) * (h⁻¹.mulVec om 0) +
          (h.mulVec (fun j => admShiftVec4 g4 q j) 1) * (h⁻¹.mulVec om 1) +
          (h.mulVec (fun j => admShiftVec4 g4 q j) 2) * (h⁻¹.mulVec om 2) =
          dotProduct (fun j => admShiftVec4 g4 q j) (h.mulVec (h⁻¹.mulVec om)) := by
        have hhsym_entry : ∀ i j : Fin 3, h i j = h j i := fun i j => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsym_h.eq j) i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hhsym_entry 0 1, hhsym_entry 0 2, hhsym_entry 1 2]
        ring
      have hn2_ne : (admLapse4 g4 q) ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
      have hν0 : ν 0 = 1 := rfl
      rw [hν0]
      have hdot_β :
          dotProduct (fun i => admShiftVec4 g4 q i)
            (h.mulVec (fun i => admShiftVec4 g4 q i)) =
          admShiftVec4 g4 q 0 * (h.mulVec (fun i => admShiftVec4 g4 q i) 0) +
          admShiftVec4 g4 q 1 * (h.mulVec (fun i => admShiftVec4 g4 q i) 1) +
          admShiftVec4 g4 q 2 * (h.mulVec (fun i => admShiftVec4 g4 q i) 2) := by
        unfold dotProduct; simp only [Fin.sum_univ_three]
      change (-(admLapse4 g4 q) ^ 2 +
        dotProduct (fun i => admShiftVec4 g4 q i) (h.mulVec (fun i => admShiftVec4 g4 q i))) *
        (-a * ((admLapse4 g4 q) ^ 2)⁻¹) +
        (h.mulVec (fun j => admShiftVec4 g4 q j) 0) *
          (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 0 + h⁻¹.mulVec om 0) +
        (h.mulVec (fun j => admShiftVec4 g4 q j) 1) *
          (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 1 + h⁻¹.mulVec om 1) +
        (h.mulVec (fun j => admShiftVec4 g4 q j) 2) *
          (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 2 + h⁻¹.mulVec om 2) = 1
      rw [hdot_β]
      have hlin :
          (-(admLapse4 g4 q) ^ 2 +
            (admShiftVec4 g4 q 0 * (h.mulVec (fun i => admShiftVec4 g4 q i) 0) +
             admShiftVec4 g4 q 1 * (h.mulVec (fun i => admShiftVec4 g4 q i) 1) +
             admShiftVec4 g4 q 2 * (h.mulVec (fun i => admShiftVec4 g4 q i) 2))) *
            (-a * ((admLapse4 g4 q) ^ 2)⁻¹) +
          (h.mulVec (fun j => admShiftVec4 g4 q j) 0) *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 0 + h⁻¹.mulVec om 0) +
          (h.mulVec (fun j => admShiftVec4 g4 q j) 1) *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 1 + h⁻¹.mulVec om 1) +
          (h.mulVec (fun j => admShiftVec4 g4 q j) 2) *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 2 + h⁻¹.mulVec om 2) =
          a * ((admLapse4 g4 q) ^ 2 * ((admLapse4 g4 q) ^ 2)⁻¹) +
            ((h.mulVec (fun j => admShiftVec4 g4 q j) 0) * (h⁻¹.mulVec om 0) +
             (h.mulVec (fun j => admShiftVec4 g4 q j) 1) * (h⁻¹.mulVec om 1) +
             (h.mulVec (fun j => admShiftVec4 g4 q j) 2) * (h⁻¹.mulVec om 2)) := by ring
      rw [hlin, mul_inv_cancel₀ hn2_ne, mul_one, h1, hβ_om]
      dsimp only [a]; ring
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      have hνi : ν (spatialIdx4 i) = om i := by
        have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
        have hi_idx : (⟨(spatialIdx4 i).val - 1, by omega⟩ : Fin 3) = i := by
          ext; simp [spatialIdx4]
        simp [ν, lateralConormal4, hne, hi_idx, om]
      rw [hνi]
      have hlhs : (g4 q).mulVec V_ν (spatialIdx4 i) =
          g4 q (spatialIdx4 i) 0 * V_ν 0 +
          g4 q (spatialIdx4 i) (spatialIdx4 0) * V_ν (spatialIdx4 0) +
          g4 q (spatialIdx4 i) (spatialIdx4 1) * V_ν (spatialIdx4 1) +
          g4 q (spatialIdx4 i) (spatialIdx4 2) * V_ν (spatialIdx4 2) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hs0, hs1, hs2]
      rw [hlhs, (hg0i i).2, hgab i 0, hgab i 1, hgab i 2, hV0, hVi 0, hVi 1, hVi 2]
      have hmv_β : (admSpatialBlock4 g4 q).mulVec (fun j => admShiftVec4 g4 q j) i =
          admSpatialBlock4 g4 q i 0 * admShiftVec4 g4 q 0 +
          admSpatialBlock4 g4 q i 1 * admShiftVec4 g4 q 1 +
          admSpatialBlock4 g4 q i 2 * admShiftVec4 g4 q 2 := by
        unfold Matrix.mulVec dotProduct; simp only [Fin.sum_univ_three]
      have hmv_om : h.mulVec (h⁻¹.mulVec om) i =
          admSpatialBlock4 g4 q i 0 * (h⁻¹.mulVec om 0) +
          admSpatialBlock4 g4 q i 1 * (h⁻¹.mulVec om 1) +
          admSpatialBlock4 g4 q i 2 * (h⁻¹.mulVec om 2) := by
        unfold Matrix.mulVec dotProduct; simp only [Fin.sum_univ_three]; rfl
      rw [hmv_β]
      have hcancel :
          (admSpatialBlock4 g4 q i 0 * admShiftVec4 g4 q 0 +
           admSpatialBlock4 g4 q i 1 * admShiftVec4 g4 q 1 +
           admSpatialBlock4 g4 q i 2 * admShiftVec4 g4 q 2) *
            (-a * ((admLapse4 g4 q) ^ 2)⁻¹) +
          admSpatialBlock4 g4 q i 0 *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 0 + h⁻¹.mulVec om 0) +
          admSpatialBlock4 g4 q i 1 *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 1 + h⁻¹.mulVec om 1) +
          admSpatialBlock4 g4 q i 2 *
            (a * ((admLapse4 g4 q) ^ 2)⁻¹ * admShiftVec4 g4 q 2 + h⁻¹.mulVec om 2) =
          h.mulVec (h⁻¹.mulVec om) i := by
        rw [hmv_om]; ring
      rw [hcancel, hhmul]
  have hginv_ν : (g4 q)⁻¹.mulVec ν = V_ν := by
    rw [← hgVν, Matrix.mulVec_mulVec]
    have hdet_g : IsUnit (g4 q).det := isUnit_det_of_lorentzian hvac.lorentzian hq_U
    rw [Matrix.nonsing_inv_mul (g4 q) hdet_g, Matrix.one_mulVec]
  have hquad_ν :
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * ν α * ν β) =
        dotProduct ν V_ν := by
    rw [← hginv_ν]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  have hval_ν : dotProduct ν V_ν = - a ^ 2 * ((admLapse4 g4 q) ^ 2)⁻¹ + s ^ 2 := by
    have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    rw [hs_sq]
    unfold dotProduct
    rw [Fin.sum_univ_four, hs0, hs1, hs2]
    dsimp only [ν, lateralConormal4, V_ν, spatialIdx4, om, a]
    simp only [Fin.sum_univ_three]
    norm_num
    ring
  have hquad_neg : (∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * ν α * ν β) < 0 := by
    rw [hquad_ν, hval_ν]
    have ha2_gt : (admLapse4 g4 q) ^ 2 * s ^ 2 < a ^ 2 := by
      have : (admLapse4 g4 q * s) ^ 2 < a ^ 2 := by nlinarith [ha_gt_ns, hns_pos]
      linarith [show (admLapse4 g4 q * s) ^ 2 = (admLapse4 g4 q) ^ 2 * s ^ 2 by ring]
    have hn2_pos : 0 < (admLapse4 g4 q) ^ 2 := sq_pos_of_pos hn_pos
    have hdiv : s ^ 2 < a ^ 2 * ((admLapse4 g4 q) ^ 2)⁻¹ := by
      rw [lt_mul_inv_iff₀ hn2_pos, mul_comm]
      exact ha2_gt
    linarith
  exact ⟨hσ_lt, hquad_neg, hTν_pos⟩

/-- Pointwise lower bound on `V 0 + ∑ i, dirRadial4 p i * V (spatialIdx4 i)` for any causal vector
`V` with `0 < V 0` at a point `p` with `spatialPart4 p ≠ 0`, `h(p).PosDef`, and `0 < n(p)`. -/
lemma causal_lateral_pairing_ge_one_sub_inwardRadialSpeed4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn_sq : 0 ≤ admLapseSq4 g4 p) (hn_pos : 0 < admLapse4 g4 p)
    (hsp_ne : spatialPart4 p ≠ 0)
    {V : Fin 4 → ℝ} (hV_causal : dotProduct V ((g4 p).mulVec V) ≤ 0) (hV0 : 0 < V 0) :
    (1 - inwardRadialSpeed4 g4 p) * V 0 ≤
      V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i) := by
  obtain ⟨_, hom_ne⟩ := sum_sq_dirRadial4 hsp_ne
  obtain ⟨hA_pos, hcauchy⟩ := inv_quad_pos_and_cauchy3 hh hom_ne
  let w : Fin 3 → ℝ := fun i => V (spatialIdx4 i) + V 0 * admShiftVec4 g4 p i
  have hw_le : dotProduct w ((admSpatialBlock4 g4 p).mulVec w) ≤
      (admLapse4 g4 p) ^ 2 * (V 0) ^ 2 := by
    have hq := adm_quadForm_eq4 g4 p hsym hh hn_sq V
    linarith
  let s : ℝ := Real.sqrt (dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p)))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p)) :=
    Real.sq_sqrt hA_pos.le
  have hcs_sq : (dotProduct (dirRadial4 p) w) ^ 2 ≤ (admLapse4 g4 p * V 0 * s) ^ 2 := by
    calc (dotProduct (dirRadial4 p) w) ^ 2
        ≤ dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p)) *
            dotProduct w ((admSpatialBlock4 g4 p).mulVec w) := hcauchy w
      _ ≤ s ^ 2 * ((admLapse4 g4 p) ^ 2 * (V 0) ^ 2) := by
          rw [← hs_sq]
          exact mul_le_mul_of_nonneg_left hw_le (sq_nonneg s)
      _ = (admLapse4 g4 p * V 0 * s) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ admLapse4 g4 p * V 0 * s :=
    mul_nonneg (mul_nonneg hn_pos.le hV0.le) hs_nonneg
  have hdot_ge : -(admLapse4 g4 p * V 0 * s) ≤ dotProduct (dirRadial4 p) w := by
    nlinarith [sq_nonneg (admLapse4 g4 p * V 0 * s + dotProduct (dirRadial4 p) w)]
  have hdot_expand : dotProduct (dirRadial4 p) w =
      (∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i)) +
        V 0 * (∑ i : Fin 3, dirRadial4 p i * admShiftVec4 g4 p i) := by
    unfold dotProduct
    dsimp only [w]
    simp only [Fin.sum_univ_three]
    ring
  have hσ_def : inwardRadialSpeed4 g4 p =
      (∑ i : Fin 3, dirRadial4 p i * admShiftVec4 g4 p i) + admLapse4 g4 p * s := rfl
  rw [hσ_def]
  linarith

/-! ### 2. Smoothness of ADM quantities, characteristic speed, and slice deformation maximum -/

/-- `ContDiffOn` of the `3 × 3` matrix determinant on `SpacetimePt4`. -/
lemma contDiffOn_det3 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j : Fin 3, ContDiffOn ℝ n (fun p => M p i j) U) :
    ContDiffOn ℝ n (fun p => (M p).det) U := by
  have hdet_eq : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3, M p (σ i) i := by
    ext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 3)),
      ContDiffOn ℝ n (fun p => ∏ i ∈ s, M p (σ i) i) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

/-- `ContDiffOn` of the `3 × 3` matrix inverse on an open/arbitrary set where `det ≠ 0`. -/
lemma contDiffOn_inv_matrix3 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j : Fin 3, ContDiffOn ℝ n (fun p => M p i j) U)
    (hdet : ∀ p ∈ U, (M p).det ≠ 0) :
    ∀ i j : Fin 3, ContDiffOn ℝ n (fun p => (M p)⁻¹ i j) U := by
  intro i j
  have hdet_cd : ContDiffOn ℝ n (fun p => (M p).det) U := contDiffOn_det3 hM
  have hadj_cd : ContDiffOn ℝ n (fun p => (M p).adjugate i j) U := by
    have hadj_eq : (fun p => (M p).adjugate i j) =
        fun p => ((M p).updateRow j (Pi.single i 1)).det := by
      ext p; rw [Matrix.adjugate_apply]
    rw [hadj_eq]
    refine contDiffOn_det3 fun a b => ?_
    by_cases ha : a = j
    · subst ha
      have : (fun p => (M p).updateRow a (Pi.single i 1) a b) =
          fun _ => (Pi.single i (1 : ℝ) : Fin 3 → ℝ) b := by
        ext p; simp [Matrix.updateRow_self]
      rw [this]; exact contDiffOn_const
    · have : (fun p => (M p).updateRow j (Pi.single i 1) a b) = fun p => M p a b := by
        ext p; simp [Matrix.updateRow_ne ha]
      rw [this]; exact hM a b
  refine ((hdet_cd.inv hdet).mul hadj_cd).congr ?_
  intro p _
  have hinv_mat : (M p)⁻¹ = ((M p).det)⁻¹ • (M p).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hinv_mat i) j

/-- Smoothness (`C^∞`) of all ADM fields and `observerDeformationNormSq4` (and continuity of
`observerDeformationNorm4` and `admShiftVec4`) on `{p ∈ U | 0 < (admSpatialBlock4 g4 p).det}`. -/
lemma contDiffOn_adm_fields4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    let U_adm : Set SpacetimePt4 := U ∩ {p | 0 < (admSpatialBlock4 g4 p).det}
    IsOpen U_adm ∧
    (∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (admSpatialBlock4 g4 p)⁻¹ i j) U_adm) ∧
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admShiftVec4 g4 p i) U_adm) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (admLapseSq4 g4) U_adm ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (admLapse4 g4) U_adm ∧
    (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admObserverVec4 g4 p μ) U_adm) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (observerDeformationNormSq4 g4) U_adm ∧
    ContinuousOn (observerDeformationNorm4 g4) U_adm := by
  intro U_adm
  have hh_cd_U : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admSpatialBlock4 g4 p i j) U :=
    fun i j => hg4 (spatialIdx4 i) (spatialIdx4 j)
  have hdet_h_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (admSpatialBlock4 g4 p).det) U :=
    contDiffOn_det3 hh_cd_U
  have hU_adm_open : IsOpen U_adm :=
    hdet_h_cd.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hg4_adm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U_adm :=
    fun α β => (hg4 α β).mono inter_subset_left
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admSpatialBlock4 g4 p i j) U_adm :=
    fun i j => (hh_cd_U i j).mono inter_subset_left
  have hhinv_cd : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (admSpatialBlock4 g4 p)⁻¹ i j) U_adm :=
    contDiffOn_inv_matrix3 hh_cd fun p hp => hp.2.ne'
  have hβ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admShiftVec4 g4 p i) U_adm := by
    intro i
    have hfn : (fun p => admShiftVec4 g4 p i) =
        fun p => ∑ j : Fin 3, (admSpatialBlock4 g4 p)⁻¹ i j * g4 p 0 (spatialIdx4 j) := by
      ext p; rfl
    rw [hfn]
    exact ContDiffOn.sum fun j _ => (hhinv_cd i j).mul (hg4_adm 0 (spatialIdx4 j))
  have hsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (admLapseSq4 g4) U_adm := by
    have hfn : admLapseSq4 g4 =
        fun p =>
          (∑ i : Fin 3, admShiftVec4 g4 p i *
            (∑ j : Fin 3, admSpatialBlock4 g4 p i j * admShiftVec4 g4 p j)) - g4 p 0 0 := by
      ext p; rfl
    rw [hfn]
    exact (ContDiffOn.sum fun i _ =>
      (hβ_cd i).mul (ContDiffOn.sum fun j _ => (hh_cd i j).mul (hβ_cd j))).sub (hg4_adm 0 0)
  have hsq_pos : ∀ p ∈ U_adm, 0 < admLapseSq4 g4 p := fun p hp =>
    (admLapse_pos_and_differentiableAt_admObserverVec4 hU
      (fun α β => (hg4 α β).of_le (by simp)) hlor hp.1 hp.2).1
  have hn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (admLapse4 g4) U_adm :=
    hsq_cd.sqrt fun p hp => (hsq_pos p hp).ne'
  have hn_ne : ∀ p ∈ U_adm, admLapse4 g4 p ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (hsq_pos p hp)).ne'
  have hT_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admObserverVec4 g4 p μ) U_adm := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have hfn : (fun p => admObserverVec4 g4 p 0) = fun p => (admLapse4 g4 p)⁻¹ := by
        ext p; simp [admObserverVec4]
      rw [hfn]; exact hn_cd.inv hn_ne
    · let i : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hfn : (fun p => admObserverVec4 g4 p μ) =
          fun p => -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p i := by
        ext p; simp [admObserverVec4, hμ, i]
      rw [hfn]; exact (hn_cd.inv hn_ne).neg.mul (hβ_cd i)
  have hlor_adm : IsLorentzianMetric4 g4 U_adm :=
    ⟨fun p hp => hlor.symm p hp.1, fun p hp => hlor.det_neg p hp.1,
     fun p hp => hlor.exists_timelike p hp.1, fun p hp => hlor.spatial_posDef p hp.1⟩
  have hginv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g4 p)⁻¹ α β) U_adm :=
    contDiffOn_inv_matrix4 hg4_adm fun p hp => (hlor.det_neg p hp.1).ne
  have hcovT_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admObserverCovec4 g4 p μ) U_adm := by
    intro μ
    have hfn : (fun p => admObserverCovec4 g4 p μ) =
        fun p => ∑ ν : Fin 4, g4 p μ ν * admObserverVec4 g4 p ν := by
      ext p; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ => (hg4_adm μ ν).mul (hT_cd ν)
  have hG_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => observerRiemannianMetric4 g4 p α β) U_adm := by
    intro α β
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => g4 p α β + 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β) U_adm
    exact (hg4_adm α β).add ((contDiffOn_const.mul (hcovT_cd α)).mul (hcovT_cd β))
  have hGinv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => observerRiemannianInv4 g4 p α β) U_adm := by
    intro α β
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => (g4 p)⁻¹ α β + 2 * admObserverVec4 g4 p α * admObserverVec4 g4 p β) U_adm
    exact (hginv_cd α β).add ((contDiffOn_const.mul (hT_cd α)).mul (hT_cd β))
  have hdT_cd : ∀ α μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => covDerivVec4 g4 (admObserverVec4 g4) p α μ) U_adm := by
    intro α μ
    rw [contDiffOn_infty]
    intro m
    have hle : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
    have h1 := contDiffOn_pderivE4 hU_adm_open (n := m) ((hT_cd μ).of_le hle) α
    have hΓ := contDiffOn_christoffel4_nat hU_adm_open
      (fun a b => (hg4_adm a b).of_le hle) hlor_adm
    have hle_m : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
    unfold covDerivVec4
    exact h1.add (ContDiffOn.sum fun ν _ => (hΓ μ α ν).mul ((hT_cd ν).of_le hle_m))
  have hdefSq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (observerDeformationNormSq4 g4) U_adm := by
    unfold observerDeformationNormSq4
    exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
      ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((hGinv_cd α β).mul (hG_cd μ ν)).mul (hdT_cd α μ)).mul (hdT_cd β ν)
  have hdef_cont : ContinuousOn (observerDeformationNorm4 g4) U_adm :=
    Real.continuous_sqrt.comp_continuousOn hdefSq_cd.continuousOn
  exact ⟨hU_adm_open, hhinv_cd, hβ_cd, hsq_cd, hn_cd, hT_cd, hdefSq_cd, hdef_cont⟩

/-- Continuity of `p ↦ dev.pullbackTimePairing Φ p (V p)` on any open subset `U' ⊆ e.target`
where `Φ` agrees with `e.symm` (`e` compatible with `dev.atlas`) and `V` is continuous. -/
lemma continuousOn_pullbackTimePairing_of_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U' : Set SpacetimePt4} (hU' : IsOpen U') (hU'_sub : U' ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U', Φ y = e.symm y)
    {V : SpacetimePt4 → Fin 4 → ℝ}
    (hV : ∀ μ : Fin 4, ContinuousOn (fun p => V p μ) U') :
    ContinuousOn (fun p => dev.pullbackTimePairing Φ p (V p)) U' := by
  intro p₀ hp₀
  apply ContinuousAt.continuousWithinAt
  obtain ⟨e₀, he₀, hΦp₀⟩ := dev.atlas.covers (Φ p₀)
  let V₀ : Set SpacetimePt4 := U' ∩ (e.symm ⁻¹' e₀.source ∩ e.target)
  have hV₀_open : IsOpen V₀ := by
    have h1 : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    rw [inter_comm e.target] at h1
    exact hU'.inter h1
  have hp₀_V₀ : p₀ ∈ V₀ :=
    ⟨hp₀, show e.symm p₀ ∈ e₀.source by rw [← hΦ p₀ hp₀]; exact hΦp₀, hU'_sub hp₀⟩
  let ψ := e₀ ∘ e.symm
  let F₀ : SpacetimePt4 → ℝ := fun p =>
    dotProduct ((jacMatrix4 ψ p).mulVec (V p))
      ((dev.gChart e₀ (ψ p)).mulVec (dev.timeVec e₀ (ψ p)))
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ V₀ :=
    (he.contDiff_to_atlas e₀ he₀).mono inter_subset_right
  have hψ_maps : MapsTo ψ V₀ e₀.target := fun y hy => e₀.map_source hy.2.1
  have hJ_cont : ∀ μ α : Fin 4, ContinuousOn (fun p => jacMatrix4 ψ p μ α) V₀ := by
    intro μ α
    have hcoord : ContDiffOn ℝ (2 : ℕ) (fun y => ψ y μ) V₀ :=
      ((contDiffOn_spacetimePt4_iff.mp hψ_cd) μ).of_le (by simp)
    exact (contDiffOn_pderivE4 hV₀_open (n := 1) hcoord α).continuousOn
  have hg_cont : ∀ μ ν : Fin 4, ContinuousOn (fun p => dev.gChart e₀ (ψ p) μ ν) V₀ :=
    fun μ ν => (dev.smooth_g e₀ he₀ μ ν).continuousOn.comp hψ_cd.continuousOn hψ_maps
  have ht_cont : ∀ ν : Fin 4, ContinuousOn (fun p => dev.timeVec e₀ (ψ p) ν) V₀ :=
    fun ν => (dev.smooth_timeVec e₀ he₀ ν).continuousOn.comp hψ_cd.continuousOn hψ_maps
  have hV_V₀ : ∀ α : Fin 4, ContinuousOn (fun p => V p α) V₀ :=
    fun α => (hV α).mono inter_subset_left
  have hF₀_cont : ContinuousOn F₀ V₀ := by
    have hfn : F₀ = fun p =>
        ∑ μ : Fin 4, (∑ α : Fin 4, jacMatrix4 ψ p μ α * V p α) *
          (∑ ν : Fin 4, dev.gChart e₀ (ψ p) μ ν * dev.timeVec e₀ (ψ p) ν) := by
      ext p; simp [F₀, Matrix.mulVec, dotProduct]
    rw [hfn]
    exact continuousOn_finsetSum Finset.univ fun μ _ =>
      (continuousOn_finsetSum Finset.univ fun α _ => (hJ_cont μ α).mul (hV_V₀ α)).mul
        (continuousOn_finsetSum Finset.univ fun ν _ => (hg_cont μ ν).mul (ht_cont ν))
  have hev : F₀ =ᶠ[nhds p₀] (fun p => dev.pullbackTimePairing Φ p (V p)) := by
    filter_upwards [hV₀_open.mem_nhds hp₀_V₀] with p hp
    have hΦp : Φ p ∈ e₀.source := by rw [hΦ p hp.1]; exact hp.2.1
    exact (pullbackTimePairing_eq_chart_pullback dev he hU' hU'_sub hΦ hp.1 he₀ hΦp (V p)).symm
  exact (hF₀_cont.continuousAt (hV₀_open.mem_nhds hp₀_V₀)).congr hev

/-- Basis expansion `mkSpacetimePt4 t x = t • basisE4 0 + ∑ i, (x i) • basisE4 (spatialIdx4 i)`. -/
lemma mkSpacetimePt4_eq_basis_sum (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x =
      t • basisE4 0 + ∑ i : Fin 3, (x i) • basisE4 (spatialIdx4 i) := by
  ext μ
  change (mkSpacetimePt4 t x) μ =
    (t • basisE4 0) μ + (∑ i : Fin 3, (x i) • basisE4 (spatialIdx4 i)) μ
  rw [spacetimePt4_sum_apply]
  have hs1 : (1 : Fin 4) = ⟨(0 : Fin 3).val + 1, by omega⟩ := rfl
  have hs2 : (2 : Fin 4) = ⟨(1 : Fin 3).val + 1, by omega⟩ := rfl
  have hs3 : (3 : Fin 4) = ⟨(2 : Fin 3).val + 1, by omega⟩ := rfl
  fin_cases μ <;> dsimp
  · simp [basisE4_apply, spatialIdx4]
  · rw [hs1, mkSpacetimePt4_succ]; simp [basisE4_apply, spatialIdx4]
  · rw [hs2, mkSpacetimePt4_succ]; simp [Fin.sum_univ_three, basisE4_apply, spatialIdx4]
  · rw [hs3, mkSpacetimePt4_succ]; simp [Fin.sum_univ_three, basisE4_apply, spatialIdx4]

/-- Norm of `mkSpacetimePt4 0 x` equals `‖x‖`. -/
lemma norm_mkSpacetimePt4_zero (x : Vec3) :
    ‖mkSpacetimePt4 0 x‖ = ‖x‖ := by
  have hsq : ‖mkSpacetimePt4 0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hs1 : (1 : Fin 4) = ⟨(0 : Fin 3).val + 1, by omega⟩ := rfl
    have hs2 : (2 : Fin 4) = ⟨(1 : Fin 3).val + 1, by omega⟩ := rfl
    have hs3 : (3 : Fin 4) = ⟨(2 : Fin 3).val + 1, by omega⟩ := rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3,
        mkSpacetimePt4_zero, mkSpacetimePt4_succ, mkSpacetimePt4_succ, mkSpacetimePt4_succ]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (mkSpacetimePt4 0 x), norm_nonneg x]

/-- Smoothness (`C^∞`) of `inwardRadialSpeed4 g4` on the open set where `det h > 0`,
`spatialPart4 p ≠ 0`, and `dirRadial4 p ⬝ᵥ h(p)⁻¹ *ᵥ dirRadial4 p > 0`. -/
lemma contDiffOn_inwardRadialSpeed4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    let U_pos : Set SpacetimePt4 :=
      {p ∈ U ∩ {p | 0 < (admSpatialBlock4 g4 p).det} |
        spatialPart4 p ≠ 0 ∧
        0 < dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p))}
    IsOpen U_pos ∧ ContDiffOn ℝ (⊤ : ℕ∞) (inwardRadialSpeed4 g4) U_pos := by
  intro U_pos
  obtain ⟨hU_adm_open, hhinv_adm, hβ_adm, _, hn_adm, _, _, _⟩ :=
    contDiffOn_adm_fields4 hU hg4 hlor
  let U_adm : Set SpacetimePt4 := U ∩ {p | 0 < (admSpatialBlock4 g4 p).det}
  let sqNormSp : SpacetimePt4 → ℝ := fun p => ∑ i : Fin 3, (p (spatialIdx4 i)) ^ 2
  have hsqNorm_cd : ContDiff ℝ (⊤ : ℕ∞) sqNormSp :=
    ContDiff.sum fun i _ => ((coordCLM4 (spatialIdx4 i)).contDiff).pow 2
  have hsp_ne_iff : ∀ p : SpacetimePt4, spatialPart4 p ≠ 0 ↔ 0 < sqNormSp p := by
    intro p
    have heq : ‖spatialPart4 p‖ ^ 2 = sqNormSp p := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, spatialPart4_apply]
      rfl
    constructor
    · intro hne
      rw [← heq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    · intro hpos hzero
      rw [hzero, norm_zero, zero_pow (by decide)] at heq
      linarith
  let U_rad : Set SpacetimePt4 := U_adm ∩ {p | 0 < sqNormSp p}
  have hU_rad_open : IsOpen U_rad :=
    hU_adm_open.inter (isOpen_lt continuous_const hsqNorm_cd.continuous)
  have hnormSp_eq : ∀ p : SpacetimePt4, ‖spatialPart4 p‖ = Real.sqrt (sqNormSp p) := by
    intro p
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, spatialPart4_apply]
    rfl
  have hnormSp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ‖spatialPart4 p‖) U_rad := by
    have hfn : (fun p => ‖spatialPart4 p‖) = fun p => Real.sqrt (sqNormSp p) := by
      ext p; exact hnormSp_eq p
    rw [hfn]
    exact hsqNorm_cd.contDiffOn.sqrt fun p hp => hp.2.ne'
  have hnormSp_ne : ∀ p ∈ U_rad, ‖spatialPart4 p‖ ≠ 0 := fun p hp =>
    (norm_pos_iff.mpr ((hsp_ne_iff p).mpr hp.2)).ne'
  have hdir_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => dirRadial4 p i) U_rad := by
    intro i
    have hfn : (fun p => dirRadial4 p i) =
        fun p => p (spatialIdx4 i) * (‖spatialPart4 p‖)⁻¹ := by
      ext p; rw [dirRadial4, spatialPart4_apply, div_eq_mul_inv]; rfl
    rw [hfn]
    exact (coordCLM4 (spatialIdx4 i)).contDiff.contDiffOn.mul (hnormSp_cd.inv hnormSp_ne)
  let quadF : SpacetimePt4 → ℝ := fun p =>
    dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p))
  have hquad_cd : ContDiffOn ℝ (⊤ : ℕ∞) quadF U_rad := by
    have hfn : quadF = fun p =>
        ∑ i : Fin 3, dirRadial4 p i *
          (∑ j : Fin 3, (admSpatialBlock4 g4 p)⁻¹ i j * dirRadial4 p j) := by
      ext p; rfl
    rw [hfn]
    exact ContDiffOn.sum fun i _ =>
      (hdir_cd i).mul (ContDiffOn.sum fun j _ =>
        ((hhinv_adm i j).mono inter_subset_left).mul (hdir_cd j))
  have hU_pos_eq : U_pos = U_rad ∩ quadF ⁻¹' Ioi (0 : ℝ) := by
    ext p
    simp only [U_pos, U_rad, U_adm, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_Ioi, hsp_ne_iff, quadF]
    tauto
  rw [hU_pos_eq]
  have hU_pos_open : IsOpen (U_rad ∩ quadF ⁻¹' Ioi (0 : ℝ)) :=
    hquad_cd.continuousOn.isOpen_inter_preimage hU_rad_open isOpen_Ioi
  refine ⟨hU_pos_open, ?_⟩
  have hsub_adm : U_rad ∩ quadF ⁻¹' Ioi (0 : ℝ) ⊆ U_adm :=
    inter_subset_left.trans inter_subset_left
  have hsub_rad : U_rad ∩ quadF ⁻¹' Ioi (0 : ℝ) ⊆ U_rad := inter_subset_left
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (quadF p))
      (U_rad ∩ quadF ⁻¹' Ioi (0 : ℝ)) :=
    (hquad_cd.mono hsub_rad).sqrt fun p hp => hp.2.ne'
  unfold inwardRadialSpeed4
  exact (ContDiffOn.sum fun i _ =>
    ((hdir_cd i).mono hsub_rad).mul ((hβ_adm i).mono hsub_adm)).add
      ((hn_adm.mono hsub_adm).mul hsqrt_cd)

/-- For any admissible shrinking-cone window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` and any
`0 < r ≤ R`, `t ↦ windowDeformationMax4 dev Φ t` is continuous and nonnegative on `Icc (-R) (-r)`,
and `τ ↦ τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2` is `IntervalIntegrable` on `r..R`. -/
lemma continuousOn_windowDeformationMax4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ R) :
    ContinuousOn (windowDeformationMax4 dev Φ) (Icc (-R) (-r)) ∧
    (∀ t ∈ Icc (-R) (-r), 0 ≤ windowDeformationMax4 dev Φ t) ∧
    IntervalIntegrable (fun τ : ℝ => τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) volume r R := by
  let g4 := dev.pullbackMetric Φ
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hg4_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  obtain ⟨_, _, _, _, _, _, _, hdef_cont⟩ :=
    contDiffOn_adm_fields4 hU_open hg4_cd hvac.lorentzian
  let U_adm : Set SpacetimePt4 := W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det}
  let I : Set ℝ := Icc (-R) (-r)
  let B₁ : Set Vec3 := Metric.closedBall (0 : Vec3) 1
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall (0 : Vec3) 1
  have hB₁_ne : B₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hball_eq : ∀ t ∈ I,
      Metric.closedBall (0 : Vec3) (-t) = (fun u : Vec3 => (-t) • u) '' B₁ := by
    intro t ht
    have ht_pos : 0 < -t := by linarith [ht.2, hr_pos]
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, mem_image, B₁]
    constructor
    · intro hx
      refine ⟨(-t)⁻¹ • x, ?_, smul_inv_smul₀ ht_pos.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      exact (inv_mul_le_one₀ ht_pos).mpr hx
    · rintro ⟨u, hu, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      nlinarith
  let param : ℝ × Vec3 → SpacetimePt4 := fun z => mkSpacetimePt4 z.1 ((-z.1) • z.2)
  have hparam_cont : Continuous param := by
    have hfn : param = fun z : ℝ × Vec3 =>
        z.1 • basisE4 0 + ∑ i : Fin 3, ((-z.1) * z.2 i) • basisE4 (spatialIdx4 i) := by
      ext z μ
      rw [show param z = mkSpacetimePt4 z.1 ((-z.1) • z.2) from rfl,
          mkSpacetimePt4_eq_basis_sum]
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hfn]
    refine (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun i _ => ?_)
    have hci : Continuous (fun z : ℝ × Vec3 => z.2 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_snd
    exact ((continuous_fst.neg.mul hci).smul continuous_const)
  have hparam_maps : MapsTo param (I ×ˢ B₁) U_adm := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht_pos : 0 < -t := by linarith [ht.2, hr_pos]
    have hu_le : ‖u‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall] using hu
    have hcone : param (t, u) ∈ shrinkingCone4 R := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [param] using ht.1
      · simp only [param, mkSpacetimePt4_zero]; linarith [ht.2, hr_pos]
      · simp only [param, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        nlinarith
    exact ⟨W.cone_subset_target hcone, (W.spatial_posDef _ hcone).det_pos⟩
  let F : ℝ × Vec3 → ℝ := fun z => observerDeformationNorm4 g4 (param z)
  have hF_cont : ContinuousOn F (I ×ˢ B₁) :=
    hdef_cont.comp hparam_cont.continuousOn hparam_maps
  have hF_unif : UniformContinuousOn F (I ×ˢ B₁) :=
    (isCompact_Icc.prod hB₁_comp).uniformContinuousOn_of_continuous hF_cont
  have hH_eq : ∀ t ∈ I,
      windowDeformationMax4 dev Φ t = sSup ((fun u : Vec3 => F (t, u)) '' B₁) := by
    intro t ht
    unfold windowDeformationMax4
    rw [hball_eq t ht, ← image_comp]
    rfl
  have hF_slice_bdd : ∀ t ∈ I, BddAbove ((fun u : Vec3 => F (t, u)) '' B₁) := by
    intro t ht
    have hslice_cont : ContinuousOn (fun u : Vec3 => F (t, u)) B₁ :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨ht, hu⟩)
    exact (hB₁_comp.image_of_continuousOn hslice_cont).bddAbove
  have hH_nonneg : ∀ t ∈ I, 0 ≤ windowDeformationMax4 dev Φ t := by
    intro t ht
    rw [hH_eq t ht]
    have h0_mem : F (t, 0) ∈ (fun u : Vec3 => F (t, u)) '' B₁ :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    exact le_trans (Real.sqrt_nonneg _) (le_csSup (hF_slice_bdd t ht) h0_mem)
  have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) I := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun t₂ ht₂ hdist => ?_⟩
    rw [hH_eq t₂ ht₂, hH_eq t₁ ht₁, Real.dist_eq]
    have hpair_lt : ∀ u ∈ B₁, |F (t₁, u) - F (t₂, u)| < ε / 2 := by
      intro u hu
      have hd : dist (t₁, u) (t₂, u) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact hdist
      simpa [Real.dist_eq] using hδ (t₁, u) ⟨ht₁, hu⟩ (t₂, u) ⟨ht₂, hu⟩ hd
    have hle12 : sSup ((fun u : Vec3 => F (t₁, u)) '' B₁) ≤
        sSup ((fun u : Vec3 => F (t₂, u)) '' B₁) + ε / 2 := by
      refine csSup_le (hB₁_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 : F (t₁, u) ≤ F (t₂, u) + ε / 2 := by linarith [(abs_lt.mp (hpair_lt u hu)).2]
      have h2 : F (t₂, u) ≤ sSup ((fun u : Vec3 => F (t₂, u)) '' B₁) :=
        le_csSup (hF_slice_bdd t₂ ht₂) ⟨u, hu, rfl⟩
      linarith
    have hle21 : sSup ((fun u : Vec3 => F (t₂, u)) '' B₁) ≤
        sSup ((fun u : Vec3 => F (t₁, u)) '' B₁) + ε / 2 := by
      refine csSup_le (hB₁_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 : F (t₂, u) ≤ F (t₁, u) + ε / 2 := by linarith [(abs_lt.mp (hpair_lt u hu)).1]
      have h2 : F (t₁, u) ≤ sSup ((fun u : Vec3 => F (t₁, u)) '' B₁) :=
        le_csSup (hF_slice_bdd t₁ ht₁) ⟨u, hu, rfl⟩
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have hint : IntervalIntegrable (fun τ : ℝ => τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2)
      volume r R := by
    have huIcc : Set.uIcc r R = Icc r R := Set.uIcc_of_le hr_le
    have hneg_maps : MapsTo (fun τ : ℝ => -τ) (Icc r R) I := fun τ hτ =>
      ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩
    have hcont_int : ContinuousOn (fun τ : ℝ => τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2)
        (Set.uIcc r R) := by
      rw [huIcc]
      exact continuousOn_id.mul ((hH_cont.comp continuous_neg.continuousOn hneg_maps).pow 2)
    exact hcont_int.intervalIntegrable
  exact ⟨hH_cont, hH_nonneg, hint⟩

/-! ### 3. Dyadic slice-shell compactness, ADM collar margin, and radial Lipschitz bound -/

/-- Compact `n`-th dyadic cone slab
`K_n = {p ∈ D(R) | -R 2^{-n} ≤ p 0 ≤ -R 2^{-(n+1)}}`. -/
def dyadicConeSlab4 (R : ℝ) (n : ℕ) : Set SpacetimePt4 :=
  {p : SpacetimePt4 |
    -R * ((1 / 2 : ℝ) ^ n) ≤ p 0 ∧
    p 0 ≤ -R * ((1 / 2 : ℝ) ^ (n + 1)) ∧
    ‖spatialPart4 p‖ ≤ -p 0}

/-- Compact `c`-thickened `n`-th dyadic cone slab
`K_n(c) = {p | -R 2^{-n} ≤ p 0 ≤ -R 2^{-(n+1)}, ‖spatialPart4 p‖ ≤ -p 0 + c}`. -/
def dyadicThickSlab4 (R : ℝ) (n : ℕ) (c : ℝ) : Set SpacetimePt4 :=
  {p : SpacetimePt4 |
    -R * ((1 / 2 : ℝ) ^ n) ≤ p 0 ∧
    p 0 ≤ -R * ((1 / 2 : ℝ) ^ (n + 1)) ∧
    ‖spatialPart4 p‖ ≤ -p 0 + c}

/-- Basis expansion `v = ∑ i : Fin 3, (v i) • EuclideanSpace.single i 1` on `Vec3`. -/
lemma vec3_eq_sum_single (v : Vec3) :
    v = ∑ i : Fin 3, (v i) • (EuclideanSpace.single i (1 : ℝ)) := by
  have hsingle : ∀ i j : Fin 3, (EuclideanSpace.single i (1 : ℝ) : Vec3) j = if j = i then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  ext j
  have hsum := congrFun (WithLp.ofLp_sum 2 (Fin 3 → ℝ) Finset.univ
    (fun i : Fin 3 => (v i) • (EuclideanSpace.single i (1 : ℝ) : Vec3))) j
  change v j = (∑ i : Fin 3, (v i) • (EuclideanSpace.single i (1 : ℝ) : Vec3)).ofLp j
  rw [hsum, Finset.sum_apply, Fin.sum_univ_three]
  change v j = v 0 * (EuclideanSpace.single 0 (1 : ℝ) : Vec3) j +
    v 1 * (EuclideanSpace.single 1 (1 : ℝ) : Vec3) j +
    v 2 * (EuclideanSpace.single 2 (1 : ℝ) : Vec3) j
  rw [hsingle 0 j, hsingle 1 j, hsingle 2 j]
  fin_cases j <;> simp

/-- Continuity of `spatialPart4 : SpacetimePt4 → Vec3`. -/
lemma continuous_spatialPart4 : Continuous spatialPart4 := by
  have hfn : spatialPart4 = fun p : SpacetimePt4 =>
      ∑ i : Fin 3, (p (spatialIdx4 i)) • (EuclideanSpace.single i (1 : ℝ)) := by
    ext p j
    rw [vec3_eq_sum_single (spatialPart4 p)]
    rfl
  rw [hfn]
  exact continuous_finsetSum _ fun i _ =>
    (coordCLM4 (spatialIdx4 i)).continuous.smul continuous_const

/-- Compactness of `dyadicThickSlab4 R n c` for any `R, c : ℝ` and `n : ℕ`. -/
lemma isCompact_dyadicThickSlab4 (R : ℝ) (n : ℕ) (c : ℝ) :
    IsCompact (dyadicThickSlab4 R n c) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hc1 : IsClosed {p : SpacetimePt4 | -R * ((1 / 2 : ℝ) ^ n) ≤ p 0} :=
      isClosed_le continuous_const (coordCLM4 0).continuous
    have hc2 : IsClosed {p : SpacetimePt4 | p 0 ≤ -R * ((1 / 2 : ℝ) ^ (n + 1))} :=
      isClosed_le (coordCLM4 0).continuous continuous_const
    have hc3 : IsClosed {p : SpacetimePt4 | ‖spatialPart4 p‖ ≤ -p 0 + c} :=
      isClosed_le continuous_spatialPart4.norm
        ((coordCLM4 0).continuous.neg.add continuous_const)
    have hset : dyadicThickSlab4 R n c =
        {p : SpacetimePt4 | -R * ((1 / 2 : ℝ) ^ n) ≤ p 0} ∩
          ({p : SpacetimePt4 | p 0 ≤ -R * ((1 / 2 : ℝ) ^ (n + 1))} ∩
            {p : SpacetimePt4 | ‖spatialPart4 p‖ ≤ -p 0 + c}) := by
      ext p; rfl
    rw [hset]
    exact hc1.inter (hc2.inter hc3)
  · let M_rad : ℝ := |R| + |c| + 1
    refine (Metric.isBounded_closedBall (x := (0 : SpacetimePt4)) (r := 2 * M_rad)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpow1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpow2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hp0_abs : |p 0| ≤ |R| := by
      have hRabs : -|R| ≤ R ∧ R ≤ |R| := ⟨neg_abs_le R, le_abs_self R⟩
      have h1 : -|R| ≤ -R * ((1 / 2 : ℝ) ^ n) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      have h2 : -R * ((1 / 2 : ℝ) ^ (n + 1)) ≤ |R| := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
      rw [abs_le]
      exact ⟨le_trans h1 hp.1, le_trans hp.2.1 h2⟩
    have hsp_le : ‖spatialPart4 p‖ ≤ |R| + |c| := by
      have h1 : -p 0 ≤ |p 0| := neg_le_abs _
      have h2 : c ≤ |c| := le_abs_self c
      linarith [hp.2.2]
    have hnorm_sq : ‖p‖ ^ 2 ≤ (2 * M_rad) ^ 2 := by
      have hp_eq : ‖p‖ ^ 2 = (p 0) ^ 2 + ‖spatialPart4 p‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [Fin.sum_univ_four, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, spatialPart4_apply]
        have hi0 : (⟨(0 : Fin 3).val + 1, by omega⟩ : Fin 4) = 1 := rfl
        have hi1 : (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 4) = 2 := rfl
        have hi2 : (⟨(2 : Fin 3).val + 1, by omega⟩ : Fin 4) = 3 := rfl
        rw [hi0, hi1, hi2]
        ring
      rw [hp_eq, ← sq_abs (p 0)]
      have hM_pos : 0 < M_rad := by dsimp [M_rad]; positivity
      nlinarith [abs_nonneg (p 0), norm_nonneg (spatialPart4 p), abs_nonneg R, abs_nonneg c]
    have h2M_nonneg : 0 ≤ 2 * M_rad := by dsimp [M_rad]; positivity
    nlinarith [norm_nonneg p]

/-- Compactness of `dyadicConeSlab4 R n`. -/
lemma isCompact_dyadicConeSlab4 (R : ℝ) (n : ℕ) :
    IsCompact (dyadicConeSlab4 R n) := by
  have heq : dyadicConeSlab4 R n = dyadicThickSlab4 R n 0 := by
    ext p; simp [dyadicConeSlab4, dyadicThickSlab4]
  rw [heq]
  exact isCompact_dyadicThickSlab4 R n 0

/-- Entrywise perturbation bound for `3 × 3` quadratic forms on `Vec3`:
if `|A i j - B i j| ≤ η` (`η ≥ 0`) for all `i, j : Fin 3`, then
`|v^T A v - v^T B v| ≤ 9 * η * ‖v‖ ^ 2`. -/
lemma mat3_quad_sub_abs_le {A B : Matrix (Fin 3) (Fin 3) ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hAB : ∀ i j : Fin 3, |A i j - B i j| ≤ η) (v : Vec3) :
    |dotProduct (fun i => v i) (A.mulVec (fun i => v i)) -
      dotProduct (fun i => v i) (B.mulVec (fun i => v i))| ≤ 9 * η * ‖v‖ ^ 2 := by
  have hv_norm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hvi_le : ∀ i : Fin 3, |v i| ≤ ‖v‖ := by
    intro i
    have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [sq_abs, hv_norm_sq]
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    nlinarith [abs_nonneg (v i), norm_nonneg v]
  have hrew :
      dotProduct (fun i => v i) (A.mulVec (fun i => v i)) -
        dotProduct (fun i => v i) (B.mulVec (fun i => v i)) =
      ∑ i : Fin 3, ∑ j : Fin 3, (A i j - B i j) * v i * v j := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hrew]
  calc |∑ i : Fin 3, ∑ j : Fin 3, (A i j - B i j) * v i * v j|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(A i j - B i j) * v i * v j| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, η * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hprod : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
          have := mul_le_mul (hvi_le i) (hvi_le j) (abs_nonneg _) (norm_nonneg v)
          linarith [show ‖v‖ * ‖v‖ = ‖v‖ ^ 2 by ring]
        calc |A i j - B i j| * |v i| * |v j|
            = |A i j - B i j| * (|v i| * |v j|) := by ring
          _ ≤ η * ‖v‖ ^ 2 :=
              mul_le_mul (hAB i j) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hη
    _ = 9 * η * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

/-- **Dyadic Collar Margin and Radial Characteristic Lipschitz Bound**:
For every `n : ℕ`, there exist a collar margin `c_n > 0` and a radial Lipschitz bound `K_n ≥ 1`
on the `n`-th dyadic time interval `τ ∈ [R 2^{-(n+1)}, R 2^{-n}]` such that `K_n(c_n)` lies in
`W.chart.target`, preserves all ADM bounds within factor `2` and `|∇T|_G ≤ H(t) + 1`, and controls
radial increments of `inwardRadialSpeed4` by `K_n * s`. -/
lemma exists_dyadic_collar_margin_and_lipschitz4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (n : ℕ) :
    let a_n : ℝ := R * ((1 / 2 : ℝ) ^ (n + 1))
    let b_n : ℝ := R * ((1 / 2 : ℝ) ^ n)
    let g4 := dev.pullbackMetric Φ
    ∃ (c_n K_n : ℝ),
      0 < c_n ∧
      c_n ≤ min (R * ((1 / 2 : ℝ) ^ (n + 3))) (W.δ_base / 4) ∧
      1 ≤ K_n ∧
      dyadicThickSlab4 R n c_n ⊆ W.chart.target ∧
      (∀ p ∈ dyadicThickSlab4 R n c_n,
        (admSpatialBlock4 g4 p).PosDef ∧
        (2 * Λ)⁻¹ ≤ admLapse4 g4 p ∧ admLapse4 g4 p ≤ 2 * Λ ∧
        (∀ v : Vec3,
          (2 * Λ)⁻¹ * ‖v‖ ^ 2 ≤
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ∧
          dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ≤
            (2 * Λ) * ‖v‖ ^ 2) ∧
        ‖admShiftVec4 g4 p‖ ≤ 2 * Λ ∧
        dev.pullbackTimePairing Φ p (admObserverVec4 g4 p) < 0 ∧
        observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ (p 0) + 1) ∧
      (∀ τ ∈ Icc a_n b_n, ∀ om : Vec3, ‖om‖ = 1 → ∀ s ∈ Icc (0 : ℝ) c_n,
        |inwardRadialSpeed4 g4 (mkSpacetimePt4 (-τ) ((τ + s) • om)) -
          inwardRadialSpeed4 g4 (mkSpacetimePt4 (-τ) (τ • om))| ≤ K_n * s) := by
  intro a_n b_n g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have ha_pos : 0 < a_n := mul_pos hR (pow_pos (by norm_num) _)
  have hb_pos : 0 < b_n := mul_pos hR (pow_pos (by norm_num) _)
  have hab_le : a_n ≤ b_n := by
    dsimp [a_n, b_n]; rw [pow_succ]; linarith
  have hb_le_R : b_n ≤ R := by
    dsimp [b_n]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hg4_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  obtain ⟨hU_adm_open, _, hβ_adm, _, hn_adm, hT_adm, _, hdef_cont⟩ :=
    contDiffOn_adm_fields4 hU_open hg4_cd hvac.lorentzian
  let U_adm : Set SpacetimePt4 := W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det}
  have hKn_cone : dyadicConeSlab4 R n ⊆ shrinkingCone4 R := by
    intro p hp
    refine ⟨?_, ?_, hp.2.2⟩
    · linarith [hp.1, hb_le_R]
    · linarith [hp.2.1, ha_pos]
  have hKn_adm : dyadicConeSlab4 R n ⊆ U_adm := fun p hp =>
    ⟨W.cone_subset_target (hKn_cone hp), (W.spatial_posDef p (hKn_cone hp)).det_pos⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    (isCompact_dyadicConeSlab4 R n).exists_cthickening_subset_open hU_adm_open hKn_adm
  let cap_n : ℝ := min (R * ((1 / 2 : ℝ) ^ (n + 3))) (W.δ_base / 4)
  have hcap_pos : 0 < cap_n :=
    lt_min (mul_pos hR (pow_pos (by norm_num) _)) (by linarith [W.δ_base_pos])
  let δ₁ : ℝ := min δ₀ cap_n
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos hcap_pos
  -- Radial projection onto `dyadicConeSlab4 R n` with distance `≤ c`.
  let proj_n : SpacetimePt4 → SpacetimePt4 := fun p =>
    if ‖spatialPart4 p‖ ≤ -p 0 then p
    else mkSpacetimePt4 (p 0) (((-p 0) / ‖spatialPart4 p‖) • spatialPart4 p)
  have hproj_prop : ∀ {c : ℝ}, 0 ≤ c → ∀ p ∈ dyadicThickSlab4 R n c,
      proj_n p ∈ dyadicConeSlab4 R n ∧ (proj_n p) 0 = p 0 ∧ dist p (proj_n p) ≤ c := by
    intro c hc p hp
    by_cases hle : ‖spatialPart4 p‖ ≤ -p 0
    · have hproj_eq : proj_n p = p := by simp [proj_n, hle]
      rw [hproj_eq, dist_self]
      exact ⟨⟨hp.1, hp.2.1, hle⟩, rfl, hc⟩
    · have hgt : -p 0 < ‖spatialPart4 p‖ := lt_of_not_ge hle
      have hp0_neg : p 0 < 0 := by linarith [hp.2.1, ha_pos]
      have htau_pos : 0 < -p 0 := neg_pos.mpr hp0_neg
      have hsp_pos : 0 < ‖spatialPart4 p‖ := lt_trans htau_pos hgt
      have hproj_eq : proj_n p =
          mkSpacetimePt4 (p 0) (((-p 0) / ‖spatialPart4 p‖) • spatialPart4 p) := by
        simp [proj_n, hle]
      rw [hproj_eq]
      have hnorm_proj : ‖((-p 0) / ‖spatialPart4 p‖) • spatialPart4 p‖ = -p 0 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg htau_pos.le hsp_pos.le),
            div_mul_cancel₀ (-p 0) hsp_pos.ne']
      refine ⟨⟨?_, ?_, ?_⟩, mkSpacetimePt4_zero _ _, ?_⟩
      · simpa using hp.1
      · simpa using hp.2.1
      · simp [spatialPart4_mkSpacetimePt4, hnorm_proj]
      · have hdiff_eq :
            p - mkSpacetimePt4 (p 0) (((-p 0) / ‖spatialPart4 p‖) • spatialPart4 p) =
              mkSpacetimePt4 0
                (((‖spatialPart4 p‖ - (-p 0)) / ‖spatialPart4 p‖) • spatialPart4 p) := by
          ext μ
          by_cases hμ : μ = 0
          · subst hμ; simp
          · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = ⟨i.val + 1, by omega⟩ :=
              ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp; omega⟩
            simp only [PiLp.sub_apply, mkSpacetimePt4_succ, PiLp.smul_apply, smul_eq_mul,
              spatialPart4_apply]
            have hne : ‖spatialPart4 p‖ ≠ 0 := hsp_pos.ne'
            field_simp [hne]
        rw [dist_eq_norm, hdiff_eq, norm_mkSpacetimePt4_zero, norm_smul]
        have hdiff_pos : 0 ≤ ‖spatialPart4 p‖ - (-p 0) := sub_nonneg.mpr hgt.le
        rw [Real.norm_of_nonneg (div_nonneg hdiff_pos hsp_pos.le),
            div_mul_cancel₀ _ hsp_pos.ne']
        linarith [hp.2.2]
  let D_n : Set SpacetimePt4 := dyadicThickSlab4 R n δ₁
  have hDn_comp : IsCompact D_n := isCompact_dyadicThickSlab4 R n δ₁
  have hDn_adm : D_n ⊆ U_adm := by
    intro p hp
    obtain ⟨hq_mem, _, hdist⟩ := hproj_prop hδ₁_pos.le p hp
    exact hδ₀_sub (Metric.mem_cthickening_of_dist_le p (proj_n p) δ₀ (dyadicConeSlab4 R n)
      hq_mem (le_trans hdist (min_le_left δ₀ cap_n)))
  -- Uniform continuity of `h`, `n`, `β`, `pullbackTimePairing · T`, and `|∇T|_G` on `D_n`.
  have hh_unif : ∀ i j : Fin 3,
      UniformContinuousOn (fun p => admSpatialBlock4 g4 p i j) D_n := fun i j =>
    hDn_comp.uniformContinuousOn_of_continuous
      (((hg4_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn).mono
        (hDn_adm.trans inter_subset_left))
  have hn_unif : UniformContinuousOn (admLapse4 g4) D_n :=
    hDn_comp.uniformContinuousOn_of_continuous (hn_adm.continuousOn.mono hDn_adm)
  have hβ_cont : ContinuousOn (admShiftVec4 g4) U_adm := by
    have hfn : admShiftVec4 g4 = fun p =>
        ∑ i : Fin 3, (admShiftVec4 g4 p i) • (EuclideanSpace.single i (1 : ℝ)) := by
      ext p j
      exact congrArg (fun v : Vec3 => v j) (vec3_eq_sum_single (admShiftVec4 g4 p))
    rw [hfn]
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      (hβ_adm i).continuousOn.smul continuousOn_const
  have hβ_unif : UniformContinuousOn (admShiftVec4 g4) D_n :=
    hDn_comp.uniformContinuousOn_of_continuous (hβ_cont.mono hDn_adm)
  let F_pair : SpacetimePt4 → ℝ := fun p =>
    dev.pullbackTimePairing Φ p (admObserverVec4 g4 p)
  have hpair_cont : ContinuousOn F_pair U_adm :=
    continuousOn_pullbackTimePairing_of_compatible dev W.compatible_chart
      hU_adm_open (inter_subset_left) (fun y hy => W.eq_symm_on_target y hy.1)
      (fun μ => (hT_adm μ).continuousOn)
  have hpair_unif : UniformContinuousOn F_pair D_n :=
    hDn_comp.uniformContinuousOn_of_continuous (hpair_cont.mono hDn_adm)
  have hdef_unif : UniformContinuousOn (observerDeformationNorm4 g4) D_n :=
    hDn_comp.uniformContinuousOn_of_continuous (hdef_cont.mono hDn_adm)
  -- Strict negative upper bound `-m_n < 0` of `F_pair` on compact nonempty `dyadicConeSlab4 R n`.
  have hKn_ne : (dyadicConeSlab4 R n).Nonempty := by
    refine ⟨mkSpacetimePt4 (-b_n) 0, ?_, ?_, ?_⟩
    · simp [b_n]
    · simp only [mkSpacetimePt4_zero]; linarith
    · simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_zero]; linarith
  have hKn_sub_Dn : dyadicConeSlab4 R n ⊆ D_n := fun p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2, hδ₁_pos]⟩
  obtain ⟨q_max, hq_max_mem, hq_max⟩ :=
    (isCompact_dyadicConeSlab4 R n).exists_isMaxOn hKn_ne
      (hpair_cont.mono (hKn_sub_Dn.trans hDn_adm))
  let m_n : ℝ := - F_pair q_max
  have hm_pos : 0 < m_n :=
    neg_pos.mpr (W.t_future_increasing q_max (hKn_cone hq_max_mem))
  have hpair_le_neg_m : ∀ q ∈ dyadicConeSlab4 R n, F_pair q ≤ - m_n := fun q hq => by
    have := isMaxOn_iff.mp hq_max q hq
    dsimp [m_n]; linarith
  -- Extract uniform-continuity moduli on `D_n`.
  have h18Λ_pos : 0 < (18 * Λ)⁻¹ := inv_pos.mpr (by linarith)
  have h2Λ_pos : 0 < (2 * Λ)⁻¹ := inv_pos.mpr (by linarith)
  choose δ_hij hδ_hij_pos hδ_hij using fun (i j : Fin 3) =>
    Metric.uniformContinuousOn_iff.mp (hh_unif i j) ((18 * Λ)⁻¹) h18Λ_pos
  have hδ_h_all : ∃ δ_h : ℝ, 0 < δ_h ∧ ∀ i j : Fin 3, δ_h ≤ δ_hij i j := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun idx : Fin 3 × Fin 3 => δ_hij idx.1 idx.2),
      ?_, fun i j => Finset.inf'_le (fun idx : Fin 3 × Fin 3 => δ_hij idx.1 idx.2)
        (Finset.mem_univ (i, j))⟩
    rw [Finset.lt_inf'_iff]
    rintro ⟨i, j⟩ _
    exact hδ_hij_pos i j
  obtain ⟨δ_h, hδ_h_pos, hδ_h_le⟩ := hδ_h_all
  obtain ⟨δ_lap, hδ_lap_pos, hδ_lap⟩ :=
    Metric.uniformContinuousOn_iff.mp hn_unif ((2 * Λ)⁻¹) h2Λ_pos
  obtain ⟨δ_sh, hδ_sh_pos, hδ_sh⟩ :=
    Metric.uniformContinuousOn_iff.mp hβ_unif Λ hΛ_pos
  obtain ⟨δ_pr, hδ_pr_pos, hδ_pr⟩ :=
    Metric.uniformContinuousOn_iff.mp hpair_unif (m_n / 2) (half_pos hm_pos)
  obtain ⟨δ_df, hδ_df_pos, hδ_df⟩ :=
    Metric.uniformContinuousOn_iff.mp hdef_unif 1 zero_lt_one
  let δ_min : ℝ := min δ₁ (min δ_h (min δ_lap (min δ_sh (min δ_pr δ_df))))
  have hδ_min_pos : 0 < δ_min :=
    lt_min hδ₁_pos (lt_min hδ_h_pos (lt_min hδ_lap_pos
      (lt_min hδ_sh_pos (lt_min hδ_pr_pos hδ_df_pos))))
  let c_n : ℝ := δ_min / 2
  have hc_pos : 0 < c_n := half_pos hδ_min_pos
  have hc_lt_min : c_n < δ_min := half_lt_self hδ_min_pos
  have hc_le_δ₁ : c_n ≤ δ₁ := le_trans hc_lt_min.le (min_le_left _ _)
  have hc_le_cap : c_n ≤ cap_n := le_trans hc_le_δ₁ (min_le_right δ₀ cap_n)
  have hsub_Dn : dyadicThickSlab4 R n c_n ⊆ D_n := fun p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2, hc_le_δ₁]⟩
  have hsub_target : dyadicThickSlab4 R n c_n ⊆ W.chart.target :=
    hsub_Dn.trans (hDn_adm.trans inter_subset_left)
  have hbounds_cn : ∀ p ∈ dyadicThickSlab4 R n c_n,
      (admSpatialBlock4 g4 p).PosDef ∧
      (2 * Λ)⁻¹ ≤ admLapse4 g4 p ∧ admLapse4 g4 p ≤ 2 * Λ ∧
      (∀ v : Vec3,
        (2 * Λ)⁻¹ * ‖v‖ ^ 2 ≤
          dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ∧
        dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ≤
          (2 * Λ) * ‖v‖ ^ 2) ∧
      ‖admShiftVec4 g4 p‖ ≤ 2 * Λ ∧
      dev.pullbackTimePairing Φ p (admObserverVec4 g4 p) < 0 ∧
      observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ (p 0) + 1 := by
    intro p hp
    have hp_Dn : p ∈ D_n := hsub_Dn hp
    obtain ⟨hq_Kn, hq0_eq, hdist_pq⟩ := hproj_prop hc_pos.le p hp
    let q := proj_n p
    have hq_cone : q ∈ shrinkingCone4 R := hKn_cone hq_Kn
    have hq_Dn : q ∈ D_n := hKn_sub_Dn hq_Kn
    have hdist_lt_min : dist p q < δ_min := lt_of_le_of_lt hdist_pq hc_lt_min
    have hd_h : dist p q < δ_h :=
      lt_of_lt_of_le hdist_lt_min ((min_le_right _ _).trans (min_le_left _ _))
    have hd_lap : dist p q < δ_lap :=
      lt_of_lt_of_le hdist_lt_min
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd_sh : dist p q < δ_sh :=
      lt_of_lt_of_le hdist_lt_min ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hd_pr : dist p q < δ_pr :=
      lt_of_lt_of_le hdist_lt_min ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hd_df : dist p q < δ_df :=
      lt_of_lt_of_le hdist_lt_min ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hinv_diff : (2 * Λ)⁻¹ = Λ⁻¹ - (2 * Λ)⁻¹ := by
      have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
      field_simp [hΛ_ne]; ring
    have h2Λ_ge : Λ + (2 * Λ)⁻¹ ≤ 2 * Λ := by
      have : (2 * Λ)⁻¹ ≤ Λ := by
        have h1 : (2 * Λ)⁻¹ ≤ (4 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
        linarith
      linarith
    have hh_quad : ∀ v : Vec3,
        (2 * Λ)⁻¹ * ‖v‖ ^ 2 ≤
          dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ∧
        dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) ≤
          (2 * Λ) * ‖v‖ ^ 2 := by
      intro v
      obtain ⟨hq_low, hq_high⟩ := W.spatial_metric_bounds q hq_cone v
      have hentry_lt : ∀ i j : Fin 3,
          |admSpatialBlock4 g4 p i j - admSpatialBlock4 g4 q i j| ≤ (18 * Λ)⁻¹ := fun i j =>
        le_of_lt (by
          simpa [Real.dist_eq] using
            hδ_hij i j p hp_Dn q hq_Dn (lt_of_lt_of_le hd_h (hδ_h_le i j)))
      have hdiff_quad :
          |dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) -
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 q).mulVec (fun i => v i))| ≤
          (2 * Λ)⁻¹ * ‖v‖ ^ 2 := by
        have h9 : 9 * (18 * Λ)⁻¹ * ‖v‖ ^ 2 = (2 * Λ)⁻¹ * ‖v‖ ^ 2 := by
          have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
          field_simp [hΛ_ne]; ring
        rw [← h9]
        exact mat3_quad_sub_abs_le h18Λ_pos.le hentry_lt v
      have habs := abs_le.mp hdiff_quad
      refine ⟨?_, ?_⟩
      · calc (2 * Λ)⁻¹ * ‖v‖ ^ 2
            = (Λ⁻¹ - (2 * Λ)⁻¹) * ‖v‖ ^ 2 := by rw [← hinv_diff]
          _ = Λ⁻¹ * ‖v‖ ^ 2 - (2 * Λ)⁻¹ * ‖v‖ ^ 2 := by ring
          _ ≤ dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i)) := by
              linarith only [hq_low, habs.1]
      · calc dotProduct (fun i => v i) ((admSpatialBlock4 g4 p).mulVec (fun i => v i))
            ≤ Λ * ‖v‖ ^ 2 + (2 * Λ)⁻¹ * ‖v‖ ^ 2 := by linarith only [hq_high, habs.2]
          _ = (Λ + (2 * Λ)⁻¹) * ‖v‖ ^ 2 := by ring
          _ ≤ (2 * Λ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2Λ_ge (sq_nonneg _)
    have hh_sym : (admSpatialBlock4 g4 p).IsSymm := by
      ext i j
      have hsym_g := (hvac.lorentzian.symm p (hsub_target hp)).eq
      simpa [admSpatialBlock4, Matrix.transpose_apply] using
        congrFun (congrFun hsym_g (spatialIdx4 i)) (spatialIdx4 j)
    have hh_posDef : (admSpatialBlock4 g4 p).PosDef :=
      posDef_of_lower_bound3 hh_sym h2Λ_pos fun v => (hh_quad v).1
    have hlap_bounds : (2 * Λ)⁻¹ ≤ admLapse4 g4 p ∧ admLapse4 g4 p ≤ 2 * Λ := by
      obtain ⟨_, hqn_low, hqn_high⟩ := W.lapse_bounds q hq_cone
      have hd0 := hδ_lap p hp_Dn q hq_Dn hd_lap
      rw [Real.dist_eq] at hd0
      have hd := abs_lt.mp hd0
      have hqg : admLapse4 (dev.pullbackMetric Φ) q = admLapse4 g4 q := rfl
      rw [hqg] at hqn_low hqn_high
      refine ⟨?_, ?_⟩
      · linarith only [hqn_low, hd.1, hinv_diff]
      · linarith only [hqn_high, hd.2, h2Λ_ge]
    have hsh_bound : ‖admShiftVec4 g4 p‖ ≤ 2 * Λ := by
      have hq_sh := W.shift_norm_le q hq_cone
      have hd : ‖admShiftVec4 g4 p - admShiftVec4 g4 q‖ < Λ := by
        simpa [dist_eq_norm] using hδ_sh p hp_Dn q hq_Dn hd_sh
      have htri := norm_add_le (admShiftVec4 g4 p - admShiftVec4 g4 q) (admShiftVec4 g4 q)
      rw [sub_add_cancel] at htri
      linarith only [hq_sh, hd, htri]
    have hpr_neg : dev.pullbackTimePairing Φ p (admObserverVec4 g4 p) < 0 := by
      have hq_pr := hpair_le_neg_m q hq_Kn
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hδ_pr p hp_Dn q hq_Dn hd_pr)
      change F_pair p < 0
      linarith only [hq_pr, hd.2, hm_pos]
    have hdf_bound : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ (p 0) + 1 := by
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hδ_df p hp_Dn q hq_Dn hd_df)
      have hq_le_max : observerDeformationNorm4 g4 q ≤ windowDeformationMax4 dev Φ (p 0) := by
        have hqp : q = mkSpacetimePt4 (p 0) (spatialPart4 q) := by
          rw [← hq0_eq, mkSpacetimePt4_eta]
        have hp0_mem : p 0 ∈ Icc (-R) (-a_n) :=
          ⟨by linarith only [hp.1, hb_le_R], by dsimp [a_n]; linarith only [hp.2.1]⟩
        let B_t : Set Vec3 := Metric.closedBall (0 : Vec3) (-p 0)
        have hB_comp : IsCompact B_t := isCompact_closedBall 0 (-p 0)
        have hmap_cont : ContinuousOn
            (fun x : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 (p 0) x)) B_t := by
          have hmk_cont : Continuous (fun x : Vec3 => mkSpacetimePt4 (p 0) x) := by
            have hfn : (fun x : Vec3 => mkSpacetimePt4 (p 0) x) =
                fun x => (p 0) • basisE4 0 + ∑ i : Fin 3, (x i) • basisE4 (spatialIdx4 i) := by
              ext x μ; rw [mkSpacetimePt4_eq_basis_sum]
            rw [hfn]
            exact continuous_const.add (continuous_finsetSum _ fun i _ =>
              (EuclideanSpace.proj i).continuous.smul continuous_const)
          refine hdef_cont.comp hmk_cont.continuousOn fun x hx => ?_
          have hx_le : ‖x‖ ≤ -p 0 := by simpa [B_t, Metric.mem_closedBall] using hx
          have hc : mkSpacetimePt4 (p 0) x ∈ shrinkingCone4 R :=
            ⟨by simpa using hp0_mem.1, by simp; linarith only [hp0_mem.2, ha_pos],
             by simp [spatialPart4_mkSpacetimePt4, hx_le]⟩
          exact ⟨W.cone_subset_target hc, (W.spatial_posDef _ hc).det_pos⟩
        have hbdd : BddAbove
            ((fun x : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 (p 0) x)) '' B_t) :=
          (hB_comp.image_of_continuousOn hmap_cont).bddAbove
        have hsp_mem : spatialPart4 q ∈ B_t := by
          rw [Metric.mem_closedBall, dist_zero_right, ← hq0_eq]
          exact hq_Kn.2.2
        rw [hqp]
        exact le_csSup hbdd ⟨spatialPart4 q, hsp_mem, rfl⟩
      linarith only [hd.2, hq_le_max]
    exact ⟨hh_posDef, hlap_bounds.1, hlap_bounds.2, hh_quad, hsh_bound, hpr_neg, hdf_bound⟩
  -- Radial Lipschitz bound `K_n ≥ 1` of `inwardRadialSpeed4 g4` on the compact annular shell `A_n`.
  obtain ⟨hU_pos_open, hσ_cd_top⟩ :=
    contDiffOn_inwardRadialSpeed4 hU_open hg4_cd hvac.lorentzian
  let U_pos : Set SpacetimePt4 :=
    {p ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} |
      spatialPart4 p ≠ 0 ∧
      0 < dotProduct (dirRadial4 p) ((admSpatialBlock4 g4 p)⁻¹.mulVec (dirRadial4 p))}
  let A_n : Set SpacetimePt4 :=
    {p ∈ dyadicThickSlab4 R n c_n | a_n ≤ ‖spatialPart4 p‖}
  have hAn_comp : IsCompact A_n :=
    (isCompact_dyadicThickSlab4 R n c_n).inter_right
      (isClosed_le continuous_const continuous_spatialPart4.norm)
  have hAn_sub_pos : A_n ⊆ U_pos := by
    intro p ⟨hp_th, hp_rad⟩
    have hh_pos := (hbounds_cn p hp_th).1
    have hsp_ne : spatialPart4 p ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le ha_pos hp_rad)
    obtain ⟨_, hom_ne⟩ := sum_sq_dirRadial4 hsp_ne
    exact ⟨⟨hsub_target hp_th, hh_pos.det_pos⟩, hsp_ne, (inv_quad_pos_and_cauchy3 hh_pos hom_ne).1⟩
  have hσ_cd1 : ContDiffOn ℝ (1 : ℕ) (inwardRadialSpeed4 g4) U_pos :=
    hσ_cd_top.of_le (by simp)
  have hfderiv_cont : ContinuousOn (fun p => ‖fderiv ℝ (inwardRadialSpeed4 g4) p‖) U_pos :=
    (hσ_cd1.continuousOn_fderiv_of_isOpen hU_pos_open le_rfl).norm
  obtain ⟨M_lip, hM_lip⟩ :=
    hAn_comp.exists_bound_of_continuousOn (hfderiv_cont.mono hAn_sub_pos)
  let K_n : ℝ := max 1 M_lip
  have hKn_ge : 1 ≤ K_n := le_max_left 1 M_lip
  refine ⟨c_n, K_n, hc_pos, hc_le_cap, hKn_ge, hsub_target, hbounds_cn, ?_⟩
  intro τ hτ om hom_norm s hs
  let p₀ := mkSpacetimePt4 (-τ) (τ • om)
  let p_s := mkSpacetimePt4 (-τ) ((τ + s) • om)
  have hseg_sub : segment ℝ p₀ p_s ⊆ A_n := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    have hz_eq : u • p₀ + v • p_s = mkSpacetimePt4 (-τ) ((τ + v * s) • om) := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkSpacetimePt4_zero, p₀, p_s]
        calc u * (-τ) + v * (-τ) = (u + v) * (-τ) := by ring
          _ = -τ := by rw [huv, one_mul]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = ⟨i.val + 1, by omega⟩ :=
          ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp; omega⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkSpacetimePt4_succ, p₀, p_s]
        calc u * (τ * om i) + v * ((τ + s) * om i)
            = ((u + v) * τ + v * s) * om i := by ring
          _ = (τ + v * s) * om i := by rw [huv]; ring
    rw [hz_eq]
    have hv_le1 : v ≤ 1 := by linarith only [hu, huv]
    have hvs_nonneg : 0 ≤ v * s := mul_nonneg hv hs.1
    have hvs_le : v * s ≤ c_n := by
      calc v * s ≤ 1 * c_n := mul_le_mul hv_le1 hs.2 hs.1 zero_le_one
        _ = c_n := one_mul c_n
    have htau_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ.1
    have hnorm_sp : ‖spatialPart4 (mkSpacetimePt4 (-τ) ((τ + v * s) • om))‖ = τ + v * s := by
      rw [spatialPart4_mkSpacetimePt4, norm_smul, hom_norm, mul_one,
          Real.norm_of_nonneg (by linarith only [htau_pos, hvs_nonneg])]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [mkSpacetimePt4_zero]; linarith only [hτ.2]
    · simp only [mkSpacetimePt4_zero]; linarith only [hτ.1]
    · rw [hnorm_sp, mkSpacetimePt4_zero]; linarith only [hvs_le]
    · rw [hnorm_sp]; linarith only [hτ.1, hvs_nonneg]
  have hdiff_seg : ∀ z ∈ segment ℝ p₀ p_s, DifferentiableAt ℝ (inwardRadialSpeed4 g4) z :=
    fun z hz => (hσ_cd1.contDiffAt (hU_pos_open.mem_nhds (hAn_sub_pos (hseg_sub hz)))).differentiableAt
      (by simp)
  have hbound_seg : ∀ z ∈ segment ℝ p₀ p_s, ‖fderiv ℝ (inwardRadialSpeed4 g4) z‖ ≤ K_n := by
    intro z hz
    have h1 := hM_lip z (hseg_sub hz)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_max_right 1 M_lip)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    hdiff_seg hbound_seg (convex_segment p₀ p_s)
    (left_mem_segment ℝ p₀ p_s) (right_mem_segment ℝ p₀ p_s)
  have hdiff_pts : p_s - p₀ = mkSpacetimePt4 0 (s • om) := by
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [p_s, p₀]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = ⟨i.val + 1, by omega⟩ :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp; omega⟩
      simp only [PiLp.sub_apply, mkSpacetimePt4_succ, PiLp.smul_apply, smul_eq_mul, p_s, p₀]
      ring
  have hnorm_pts : ‖p_s - p₀‖ = s := by
    rw [hdiff_pts, norm_mkSpacetimePt4_zero, norm_smul, hom_norm, mul_one,
        Real.norm_of_nonneg hs.1]
  rw [Real.norm_eq_abs, hnorm_pts] at hmvt
  exact hmvt

/-! ### 4. Smooth locally finite convex-exponent exterior collar `w(τ) = ∫_0^τ exp(-A(s)) ds` -/

/-- Bootstrapping `ContDiffOn ℝ ∞` on an open set `U ⊆ ℝ` from `HasDerivAt f (f' x) x` and
`ContDiffOn ℝ ∞ f' U`. -/
lemma contDiffOn_infty_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) :
    ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  | succ m _ =>
      intro x hx
      apply ContDiffAt.contDiffWithinAt
      have hcast : ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by norm_cast
      rw [hcast, contDiffAt_succ_iff_hasFDerivAt]
      let L := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ) : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ))
      refine ⟨fun y => L (f' y), ⟨U, hU.mem_nhds hx, fun y hy => (hderiv y hy).hasFDerivAt⟩, ?_⟩
      have hf'_m : ContDiffAt ℝ (m : ℕ) f' x :=
        (hf'.of_le (by simp)).contDiffAt (hU.mem_nhds hx)
      exact L.contDiff.contDiffAt.comp x hf'_m

/-- Smooth (`C^∞`) convex decreasing ramp `ψ : ℝ → ℝ` satisfying:
* `ψ(u) = 0` for all `u ≥ 2` and `ψ(u) ≥ 0` everywhere,
* `deriv ψ u ≤ 0` everywhere, `deriv ψ u = -1` for all `u ≤ 1`, and `ψ(u) ≥ 1 / 2` for `u ≤ 1 / 2`,
* tangent-line convexity `ψ(u₁) - ψ(u₂) ≥ (- deriv ψ u₂) * (u₂ - u₁)` for all `u₁ ≤ u₂`. -/
lemma exists_convex_collar_ramp :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ u : ℝ, 0 ≤ ψ u) ∧
      (∀ u : ℝ, 2 ≤ u → ψ u = 0) ∧
      (∀ u : ℝ, deriv ψ u ≤ 0) ∧
      (∀ u : ℝ, u ≤ 1 → deriv ψ u = -1) ∧
      (∀ u : ℝ, u ≤ 1 / 2 → 1 / 2 ≤ ψ u) ∧
      (∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → (- deriv ψ u₂) * (u₂ - u₁) ≤ ψ u₁ - ψ u₂) := by
  let b₀ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := b₀.normed volume
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := b₀.contDiff_normed
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_nonneg : ∀ w : ℝ, 0 ≤ η w := fun w => b₀.nonneg_normed w
  have hη_supp : ∀ w : ℝ, (w ≤ 1 ∨ 2 ≤ w) → η w = 0 := by
    intro w hw
    have hdist : b₀.rOut ≤ dist w (3 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ≤ |w - 3 / 2|
      rcases hw with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [η, ContDiffBump.normed, b₀.zero_of_le_dist hdist]
  have hη_int : ∫ w in (1 : ℝ)..2, η w = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      simp only [mem_Ioc, not_and_or, not_lt] at hw
      exact hη_supp w (hw.imp id fun h => le_of_lt (lt_of_not_ge h))]
    exact b₀.integral_normed
  let ψ₁ : ℝ → ℝ := fun v => ∫ w in v..(2 : ℝ), η w
  have hψ₁_deriv : ∀ v : ℝ, HasDerivAt ψ₁ (- η v) v := by
    intro v
    have hfn : ψ₁ = fun u => - ∫ w in (2 : ℝ)..u, η w := by
      ext u; dsimp [ψ₁]; rw [intervalIntegral.integral_symm 2 u]
    rw [hfn]
    exact (intervalIntegral.integral_hasDerivAt_right
      (hη_cont.intervalIntegrable 2 v)
      (hη_cont.stronglyMeasurableAtFilter volume (𝓝 v))
      hη_cont.continuousAt).neg
  have hψ₁_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₁ :=
    contDiffOn_univ.mp (contDiffOn_infty_of_hasDerivAt isOpen_univ (fun x _ => hψ₁_deriv x)
      hη_cd.neg.contDiffOn)
  have hψ₁_cont : Continuous ψ₁ := hψ₁_cd.continuous
  have hψ₁_zero : ∀ v : ℝ, 2 ≤ v → ψ₁ v = 0 := by
    intro v hv
    dsimp [ψ₁]
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ w in (2 : ℝ)..v, η w = ∫ _w in (2 : ℝ)..v, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hv] at hw
      exact hη_supp w (Or.inr hw.1)
    rw [h0, intervalIntegral.integral_zero, neg_zero]
  have hψ₁_nonneg : ∀ v : ℝ, 0 ≤ ψ₁ v := by
    intro v
    by_cases hv : v ≤ 2
    · exact intervalIntegral.integral_nonneg hv fun w _ => hη_nonneg w
    · rw [hψ₁_zero v (le_of_not_ge hv)]
  have hψ₁_one : ∀ v : ℝ, v ≤ 1 → ψ₁ v = 1 := by
    intro v hv
    dsimp [ψ₁]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable (μ := volume) v 1)
      (hη_cont.intervalIntegrable (μ := volume) 1 2), hη_int]
    have h0 : ∫ w in v..(1 : ℝ), η w = ∫ _w in v..(1 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hv] at hw
      exact hη_supp w (Or.inl hw.2)
    rw [h0, intervalIntegral.integral_zero, zero_add]
  have hψ₁_antitone : ∀ v₁ v₂ : ℝ, v₁ ≤ v₂ → ψ₁ v₂ ≤ ψ₁ v₁ := by
    intro v₁ v₂ hv
    have hdiff : ψ₁ v₁ - ψ₁ v₂ = ∫ w in v₁..v₂, η w := by
      dsimp [ψ₁]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hη_cont.intervalIntegrable (μ := volume) v₁ v₂)
        (hη_cont.intervalIntegrable (μ := volume) v₂ 2)
      linarith
    have hpos : 0 ≤ ∫ w in v₁..v₂, η w :=
      intervalIntegral.integral_nonneg hv fun w _ => hη_nonneg w
    linarith
  let ψ : ℝ → ℝ := fun u => ∫ v in u..(2 : ℝ), ψ₁ v
  have hψ_hasDeriv : ∀ u : ℝ, HasDerivAt ψ (- ψ₁ u) u := by
    intro u
    have hfn : ψ = fun x => - ∫ v in (2 : ℝ)..x, ψ₁ v := by
      ext x; dsimp [ψ]; rw [intervalIntegral.integral_symm 2 x]
    rw [hfn]
    exact (intervalIntegral.integral_hasDerivAt_right
      (hψ₁_cont.intervalIntegrable 2 u)
      (hψ₁_cont.stronglyMeasurableAtFilter volume (𝓝 u))
      hψ₁_cont.continuousAt).neg
  have hψ_deriv_eq : ∀ u : ℝ, deriv ψ u = - ψ₁ u := fun u => (hψ_hasDeriv u).deriv
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiffOn_univ.mp (contDiffOn_infty_of_hasDerivAt isOpen_univ (fun x _ => hψ_hasDeriv x)
      hψ₁_cd.neg.contDiffOn)
  have hψ_zero : ∀ u : ℝ, 2 ≤ u → ψ u = 0 := by
    intro u hu
    dsimp [ψ]
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ v in (2 : ℝ)..u, ψ₁ v = ∫ _v in (2 : ℝ)..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu] at hv
      exact hψ₁_zero v hv.1
    rw [h0, intervalIntegral.integral_zero, neg_zero]
  have hψ_nonneg : ∀ u : ℝ, 0 ≤ ψ u := by
    intro u
    by_cases hu : u ≤ 2
    · exact intervalIntegral.integral_nonneg hu fun v _ => hψ₁_nonneg v
    · rw [hψ_zero u (le_of_not_ge hu)]
  refine ⟨ψ, hψ_cd, hψ_nonneg, hψ_zero,
    fun u => by rw [hψ_deriv_eq u]; linarith [hψ₁_nonneg u],
    fun u hu => by rw [hψ_deriv_eq u, hψ₁_one u hu], ?_, ?_⟩
  · intro u hu
    have hu1 : u ≤ 1 := by linarith
    dsimp [ψ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ₁_cont.intervalIntegrable u 1) (hψ₁_cont.intervalIntegrable 1 2)]
    have h12 : 0 ≤ ∫ v in (1 : ℝ)..2, ψ₁ v :=
      intervalIntegral.integral_nonneg (by norm_num) fun v _ => hψ₁_nonneg v
    have hu1_eq : ∫ v in u..(1 : ℝ), ψ₁ v = 1 - u := by
      have hcongr : ∫ v in u..(1 : ℝ), ψ₁ v = ∫ _v in u..(1 : ℝ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hu1] at hv
        exact hψ₁_one v hv.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  · intro u₁ u₂ hu
    have hdiff : ψ u₁ - ψ u₂ = ∫ v in u₁..u₂, ψ₁ v := by
      dsimp [ψ]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hψ₁_cont.intervalIntegrable (μ := volume) u₁ u₂)
        (hψ₁_cont.intervalIntegrable (μ := volume) u₂ 2)
      linarith
    rw [hdiff, hψ_deriv_eq u₂, neg_neg]
    have hconst : ψ₁ u₂ * (u₂ - u₁) = ∫ _v in u₁..u₂, ψ₁ u₂ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const (μ := volume)) (hψ₁_cont.intervalIntegrable u₁ u₂)
      fun v hv => hψ₁_antitone v u₂ hv.2

/-- **Locally Finite Convex-Exponent Exterior Collar**:
For any `R > 0`, positive margins `c : ℕ → ℝ` (`∀ n, 0 < c n`), and radial Lipschitz constants
`K : ℕ → ℝ` (`∀ n, 1 ≤ K n`), there exists `w : ℝ → ℝ` smooth (`C^∞`) on `(0, ∞)` such that:
* `0 < w(τ)`, `0 < deriv w τ ≤ 1 / 4` for all `τ > 0`, and
* on every dyadic interval `τ ∈ [R 2^{-(n+1)}, R 2^{-n}]`, `w(τ) < c n` and
  `K n * w(τ) < deriv w τ`. -/
theorem exists_smooth_exterior_collar4 {R : ℝ} (hR : 0 < R)
    {c K : ℕ → ℝ} (hc : ∀ n : ℕ, 0 < c n) (hK : ∀ n : ℕ, 1 ≤ K n) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi (0 : ℝ)) ∧
      (∀ τ : ℝ, 0 < τ → 0 < w τ ∧ 0 < deriv w τ ∧ deriv w τ ≤ 1 / 4) ∧
      (∀ n : ℕ, ∀ τ ∈ Icc (R * ((1 / 2 : ℝ) ^ (n + 1))) (R * ((1 / 2 : ℝ) ^ n)),
        w τ < c n ∧ K n * w τ < deriv w τ) := by
  obtain ⟨ψ, hψ_cd, hψ_nonneg, hψ_zero, hψ_deriv_nonpos, hψ_deriv_neg_one,
    hψ_half, hψ_convex⟩ := exists_convex_collar_ramp
  let d : ℕ → ℝ := fun n => R * ((1 / 2 : ℝ) ^ n)
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n => mul_pos hR (pow_pos (by norm_num) n)
  let L : ℕ → ℝ := fun n => max 1 (d n * max (2 * K n) ((c n)⁻¹))
  have hL_ge_one : ∀ n : ℕ, 1 ≤ L n := fun n => le_max_left _ _
  have hL_pos : ∀ n : ℕ, 0 < L n := fun n => lt_of_lt_of_le zero_lt_one (hL_ge_one n)
  let A : ℝ → ℝ := fun τ => 2 + ∑' n : ℕ, L n * ψ (τ / d n)
  -- Uniform finite-sum representation of `A` on every half-line `Ioi τ_low` (`τ_low > 0`).
  have hexists_N : ∀ τ_low : ℝ, 0 < τ_low → ∃ N : ℕ, 2 * d N ≤ τ_low := by
    intro τ_low hτ_pos
    have htend : Tendsto (fun n : ℕ => 2 * (R * ((1 / 2 : ℝ) ^ n))) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul R).const_mul 2
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hτ_pos)).exists
    exact ⟨N, le_of_lt hN⟩
  have hA_eq_fin : ∀ {N : ℕ} {τ : ℝ}, 2 * d N ≤ τ →
      A τ = 2 + ∑ n ∈ Finset.range N, L n * ψ (τ / d n) := by
    intro N τ hNτ
    dsimp only [A]
    congr 1
    refine tsum_eq_sum fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    have hdn_le : d n ≤ d N := by
      dsimp only [d]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hR.le
    have h2 : 2 ≤ τ / d n := by
      rw [le_div_iff₀ (hd_pos n)]
      linarith
    rw [hψ_zero _ h2, mul_zero]
  let A_fin : ℕ → ℝ → ℝ := fun N τ => 2 + ∑ n ∈ Finset.range N, L n * ψ (τ / d n)
  have hAfin_hasDeriv : ∀ (N : ℕ) (τ : ℝ),
      HasDerivAt (A_fin N) (∑ n ∈ Finset.range N, (L n / d n) * deriv ψ (τ / d n)) τ := by
    intro N τ
    dsimp only [A_fin]
    simpa using (HasDerivAt.sum fun n _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / d n) ((d n)⁻¹) τ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ((d n)⁻¹)
      have h2 : HasDerivAt (fun x : ℝ => ψ (x / d n)) (deriv ψ (τ / d n) * (d n)⁻¹) τ :=
        (hψ_cd.differentiable (by simp) (τ / d n)).hasDerivAt.comp τ h1
      have h3 := h2.const_mul (L n)
      convert h3 using 1
      ring).const_add 2
  have hAfin_cd : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (A_fin N) := by
    intro N
    exact contDiff_const.add (ContDiff.sum fun n _ =>
      contDiff_const.mul (hψ_cd.comp (contDiff_id.div_const (d n))))
  have hA_cd : ContDiffOn ℝ (⊤ : ℕ∞) A (Ioi (0 : ℝ)) := by
    intro τ₀ hτ₀
    obtain ⟨N, hN⟩ := hexists_N (τ₀ / 2) (half_pos hτ₀)
    have hnhds : Ioi (τ₀ / 2) ∈ nhds τ₀ := isOpen_Ioi.mem_nhds (half_lt_self hτ₀)
    have hev : A =ᶠ[nhds τ₀] A_fin N := by
      filter_upwards [hnhds] with τ hτ
      exact hA_eq_fin (le_trans hN (le_of_lt hτ))
    exact ((hAfin_cd N).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hA_deriv_fin : ∀ {N : ℕ} {τ : ℝ}, 0 < τ → 2 * d N < τ →
      HasDerivAt A (∑ n ∈ Finset.range N, (L n / d n) * deriv ψ (τ / d n)) τ := by
    intro N τ _ hNτ
    have hev : A =ᶠ[nhds τ] A_fin N := by
      filter_upwards [isOpen_Ioi.mem_nhds hNτ] with y hy
      exact hA_eq_fin (le_of_lt hy)
    exact (hAfin_hasDeriv N τ).congr_of_eventuallyEq hev
  have hA_ge_two : ∀ τ : ℝ, 0 < τ → 2 ≤ A τ := by
    intro τ hτ
    obtain ⟨N, hN⟩ := hexists_N τ hτ
    rw [hA_eq_fin hN]
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, L n * ψ (τ / d n) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (hL_pos n).le (hψ_nonneg _)
    linarith
  have hA_convex : ∀ {s τ : ℝ}, 0 < s → s ≤ τ →
      (- deriv A τ) * (τ - s) ≤ A s - A τ := by
    intro s τ hs hsτ
    have hτ : 0 < τ := lt_of_lt_of_le hs hsτ
    obtain ⟨N, hN⟩ := hexists_N (s / 2) (half_pos hs)
    have hNs : 2 * d N < s := lt_of_le_of_lt hN (half_lt_self hs)
    have hNτ : 2 * d N < τ := lt_of_lt_of_le hNs hsτ
    rw [hA_eq_fin hNs.le, hA_eq_fin hNτ.le, (hA_deriv_fin hτ hNτ).deriv]
    have hrhs :
        (2 + ∑ n ∈ Finset.range N, L n * ψ (s / d n)) -
          (2 + ∑ n ∈ Finset.range N, L n * ψ (τ / d n)) =
        ∑ n ∈ Finset.range N, L n * (ψ (s / d n) - ψ (τ / d n)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => (mul_sub _ _ _).symm
    have hlhs :
        (- ∑ n ∈ Finset.range N, (L n / d n) * deriv ψ (τ / d n)) * (τ - s) =
        ∑ n ∈ Finset.range N, L n * ((- deriv ψ (τ / d n)) * (τ / d n - s / d n)) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hne : d n ≠ 0 := (hd_pos n).ne'
      field_simp [hne]
    rw [hrhs, hlhs]
    refine Finset.sum_le_sum fun n _ => ?_
    have hdiv_le : s / d n ≤ τ / d n := div_le_div_of_nonneg_right hsτ (hd_pos n).le
    exact mul_le_mul_of_nonneg_left (hψ_convex _ _ hdiv_le) (hL_pos n).le
  have hA_deriv_nonpos : ∀ τ : ℝ, 0 < τ → deriv A τ ≤ 0 := by
    intro τ hτ
    obtain ⟨N, hN⟩ := hexists_N (τ / 2) (half_pos hτ)
    have hNτ : 2 * d N < τ := lt_of_le_of_lt hN (half_lt_self hτ)
    rw [(hA_deriv_fin hτ hNτ).deriv]
    exact Finset.sum_nonpos fun n _ =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hL_pos n).le (hd_pos n).le) (hψ_deriv_nonpos _)
  have hA_deriv_dyadic : ∀ (n : ℕ) {τ : ℝ},
      τ ∈ Icc (R * ((1 / 2 : ℝ) ^ (n + 1))) (R * ((1 / 2 : ℝ) ^ n)) →
      max (2 * K n) ((c n)⁻¹) ≤ - deriv A τ := by
    intro n τ hτ
    have ha_pos : 0 < R * ((1 / 2 : ℝ) ^ (n + 1)) := mul_pos hR (pow_pos (by norm_num) _)
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ.1
    obtain ⟨N₀, hN₀⟩ := hexists_N (τ / 2) (half_pos hτ_pos)
    let N : ℕ := max N₀ (n + 1)
    have hNτ : 2 * d N < τ := by
      have hle : d N ≤ d N₀ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)) hR.le
      exact lt_of_le_of_lt (by linarith) (lt_of_le_of_lt hN₀ (half_lt_self hτ_pos))
    rw [(hA_deriv_fin hτ_pos hNτ).deriv, ← Finset.sum_neg_distrib]
    have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
    have hterm_nonneg : ∀ m ∈ Finset.range N, 0 ≤ -((L m / d m) * deriv ψ (τ / d m)) :=
      fun m _ => neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hL_pos m).le (hd_pos m).le) (hψ_deriv_nonpos _))
    have hsingle : -((L n / d n) * deriv ψ (τ / d n)) ≤
        ∑ m ∈ Finset.range N, -((L m / d m) * deriv ψ (τ / d m)) :=
      Finset.single_le_sum hterm_nonneg hn_mem
    have hτ_div : τ / d n ≤ 1 := (div_le_one (hd_pos n)).mpr hτ.2
    rw [hψ_deriv_neg_one _ hτ_div, mul_neg_one, neg_neg] at hsingle
    have hL_ge : max (2 * K n) ((c n)⁻¹) ≤ L n / d n := by
      rw [le_div_iff₀ (hd_pos n), mul_comm]
      exact le_max_right 1 _
    exact le_trans hL_ge hsingle
  -- Define `ρ(s) = if 0 < s then exp(-A s) else 0` and verify global continuity on `ℝ`.
  let ρ : ℝ → ℝ := fun s => if 0 < s then Real.exp (- A s) else 0
  have hρ_cd_pos : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioi (0 : ℝ)) := by
    refine (Real.contDiff_exp.comp_contDiffOn hA_cd.neg).congr ?_
    intro s hs; simp [ρ, mem_Ioi.mp hs]
  have hA_tendsto_top : ∀ B : ℝ, ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → B ≤ A s := by
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * |B|)
    let δ : ℝ := d (M + 1)
    refine ⟨δ, hd_pos (M + 1), fun s hs_pos hs_lt => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hexists_N s hs_pos
    have hN₀_ge : M + 1 ≤ N₀ := by
      by_contra hlt
      have hlt' : N₀ < M + 1 := not_le.mp hlt
      have hd_ge : d (M + 1) ≤ d N₀ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hlt')) hR.le
      have : 2 * d (M + 1) ≤ s := le_trans (by linarith) hN₀
      linarith [hd_pos (M + 1)]
    rw [hA_eq_fin hN₀]
    have hsub_sum :
        (∑ n ∈ Finset.range (M + 1), L n * ψ (s / d n)) ≤
          ∑ n ∈ Finset.range N₀, L n * ψ (s / d n) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN₀_ge)
        (fun n _ _ => mul_nonneg (hL_pos n).le (hψ_nonneg _))
    have hlower : ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
        ∑ n ∈ Finset.range (M + 1), L n * ψ (s / d n) := by
      calc ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)
          = ∑ _n ∈ Finset.range (M + 1), (1 : ℝ) * (1 / 2 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range (M + 1), L n * ψ (s / d n) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn_le : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              have hs_div : s / d n ≤ 1 / 2 := by
                rw [div_le_iff₀ (hd_pos n)]
                have hd_rel : d (M + 1) ≤ (1 / 2 : ℝ) * d n := by
                  have h1 : d (M + 1) = (1 / 2 : ℝ) * d M := by
                    dsimp only [d]; rw [pow_succ]; ring
                  rw [h1]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le) hR.le)
                    (by norm_num)
                linarith
              exact mul_le_mul (hL_ge_one n) (hψ_half _ hs_div) (by norm_num) (hL_pos n).le
    have hB_le_abs : B ≤ |B| := le_abs_self B
    push_cast at hlower
    nlinarith
  have hρ_cont : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : ρ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hx_neg] with y hy
        simp [ρ, not_lt.mpr (le_of_lt hy)]
      exact continuousAt_const.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hA_tendsto_top (- Real.log (ε / 2))
      refine ⟨δ, hδ_pos, fun y hy => ?_⟩
      have hρ0 : ρ 0 = 0 := by simp [ρ]
      rw [hρ0, Real.dist_eq, sub_zero]
      by_cases hy_pos : 0 < y
      · have hy_lt : y < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hy; exact hy
        have hAy : - Real.log (ε / 2) ≤ A y := hδ y hy_pos hy_lt
        have hρy : ρ y = Real.exp (- A y) := by simp [ρ, hy_pos]
        rw [hρy, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (- A y)
            ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.mpr (by linarith)
          _ = ε / 2 := Real.exp_log (half_pos hε)
          _ < ε := half_lt_self hε
      · have hρy : ρ y = 0 := by simp [ρ, hy_pos]
        rw [hρy, abs_zero]
        exact hε
    · exact hρ_cd_pos.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx_pos)
  -- Define `w(τ) = ∫ s in 0..τ, ρ s`.
  let w : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, ρ s
  have hw_hasDeriv : ∀ τ : ℝ, HasDerivAt w (ρ τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right
      (hρ_cont.intervalIntegrable 0 τ)
      (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
      hρ_cont.continuousAt
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi (0 : ℝ)) :=
    contDiffOn_infty_of_hasDerivAt isOpen_Ioi (fun τ _ => hw_hasDeriv τ) hρ_cd_pos
  have hexp_neg_two_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h4_lt : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 :=
            mul_lt_mul'' h2_lt_e h2_lt_e (by norm_num) (by norm_num)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by norm_num; exact h4_lt)
  have hw_pos_and_deriv : ∀ τ : ℝ, 0 < τ →
      0 < w τ ∧ 0 < deriv w τ ∧ deriv w τ ≤ 1 / 4 := by
    intro τ hτ
    have hderiv_eq : deriv w τ = Real.exp (- A τ) := by
      rw [(hw_hasDeriv τ).deriv]
      simp [ρ, hτ]
    have hderiv_pos : 0 < deriv w τ := by rw [hderiv_eq]; exact Real.exp_pos _
    have hderiv_le : deriv w τ ≤ 1 / 4 := by
      rw [hderiv_eq]
      exact le_of_lt (lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [hA_ge_two τ hτ]))
        hexp_neg_two_lt)
    -- `w(τ) > 0` by splitting at `τ / 2` and using `A(s) ≤ A(τ / 2)` on `[τ / 2, τ]`.
    have hw_split : w τ = (∫ s in (0 : ℝ)..(τ / 2), ρ s) + (∫ s in (τ / 2)..τ, ρ s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hρ_cont.intervalIntegrable 0 (τ / 2))
        (hρ_cont.intervalIntegrable (τ / 2) τ)).symm
    have h1_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(τ / 2), ρ s :=
      intervalIntegral.integral_nonneg (half_pos hτ).le fun s _ => by
        dsimp [ρ]; split_ifs with hs
        · exact (Real.exp_pos _).le
        · exact le_rfl
    have hA_anti : ∀ s ∈ Icc (τ / 2) τ, A s ≤ A (τ / 2) := by
      intro s hs
      have hconv := hA_convex (half_pos hτ) hs.1
      have hd_nonpos := hA_deriv_nonpos s (lt_of_lt_of_le (half_pos hτ) hs.1)
      have hprod_nonneg : 0 ≤ (- deriv A s) * (s - τ / 2) :=
        mul_nonneg (neg_nonneg.mpr hd_nonpos) (sub_nonneg.mpr hs.1)
      linarith
    have h2_ge : (τ / 2) * Real.exp (- A (τ / 2)) ≤ ∫ s in (τ / 2)..τ, ρ s := by
      have hconst : (τ / 2) * Real.exp (- A (τ / 2)) =
          ∫ _s in (τ / 2)..τ, Real.exp (- A (τ / 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (half_lt_self hτ).le
        intervalIntegrable_const (hρ_cont.intervalIntegrable (τ / 2) τ) fun s hs => ?_
      have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hτ) hs.1
      have hρs : ρ s = Real.exp (- A s) := by simp [ρ, hs_pos]
      rw [hρs]
      exact Real.exp_le_exp.mpr (neg_le_neg (hA_anti s hs))
    have h2_pos : 0 < (τ / 2) * Real.exp (- A (τ / 2)) :=
      mul_pos (half_pos hτ) (Real.exp_pos _)
    exact ⟨by linarith, hderiv_pos, hderiv_le⟩
  refine ⟨w, hw_cd, hw_pos_and_deriv, ?_⟩
  intro n τ hτ
  have ha_pos : 0 < R * ((1 / 2 : ℝ) ^ (n + 1)) := mul_pos hR (pow_pos (by norm_num) _)
  have hτ_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ.1
  have hB_ge : max (2 * K n) ((c n)⁻¹) ≤ - deriv A τ := hA_deriv_dyadic n hτ
  let B : ℝ := - deriv A τ
  have hK_pos : 0 < K n := lt_of_lt_of_le zero_lt_one (hK n)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hB_ge)
  have hderiv_w : deriv w τ = Real.exp (- A τ) := by
    rw [(hw_hasDeriv τ).deriv]; simp [ρ, hτ_pos]
  -- Bound `w(τ) = ∫_0^τ ρ(s) ds ≤ deriv w τ * ∫_0^τ exp(-B (τ - s)) ds < deriv w τ / B`.
  let g_exp : ℝ → ℝ := fun s => Real.exp (- A τ) * Real.exp (- B * (τ - s))
  have hg_cont : Continuous g_exp :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hρ_le_g : ∀ s ∈ Icc (0 : ℝ) τ, ρ s ≤ g_exp s := by
    intro s hs
    by_cases hs_pos : 0 < s
    · have hρs : ρ s = Real.exp (- A s) := by simp [ρ, hs_pos]
      rw [hρs]
      dsimp only [g_exp]
      rw [← Real.exp_add]
      have hconv : B * (τ - s) ≤ A s - A τ := hA_convex hs_pos hs.2
      exact Real.exp_le_exp.mpr (by linarith)
    · have hρs : ρ s = 0 := by simp [ρ, hs_pos]
      rw [hρs]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hw_le_g : w τ ≤ ∫ s in (0 : ℝ)..τ, g_exp s :=
    intervalIntegral.integral_mono_on hτ_pos.le
      (hρ_cont.intervalIntegrable 0 τ) (hg_cont.intervalIntegrable 0 τ) hρ_le_g
  -- Evaluate `∫_0^τ exp(-B (τ - s)) ds = B⁻¹ * (1 - exp(-B τ)) < B⁻¹` via FTC.
  let G_prim : ℝ → ℝ := fun s => Real.exp (- A τ) * B⁻¹ * Real.exp (- B * (τ - s))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G_prim (g_exp s) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => - B * (τ - x)) B s := by
      have h1 : HasDerivAt (fun x : ℝ => τ - x) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s τ).fun_sub (hasDerivAt_id s)
      convert h1.const_mul (-B) using 1
      ring
    have hexp := hlin.exp.const_mul (Real.exp (- A τ) * B⁻¹)
    convert hexp using 1
    dsimp [g_exp]
    have hB_ne : B ≠ 0 := hB_pos.ne'
    field_simp [hB_ne]
  have hg_int_eq : ∫ s in (0 : ℝ)..τ, g_exp s = G_prim τ - G_prim 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hG_deriv s) (hg_cont.intervalIntegrable 0 τ)
  have hG_tau : G_prim τ = deriv w τ * B⁻¹ := by
    dsimp [G_prim]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, hderiv_w]
  have hG0_pos : 0 < G_prim 0 := by
    dsimp [G_prim]
    exact mul_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr hB_pos)) (Real.exp_pos _)
  have hw_lt_ratio : w τ < deriv w τ * B⁻¹ := by linarith
  have hw_deriv_pos : 0 < deriv w τ := (hw_pos_and_deriv τ hτ_pos).2.1
  have hw_deriv_le : deriv w τ ≤ 1 / 4 := (hw_pos_and_deriv τ hτ_pos).2.2
  refine ⟨?_, ?_⟩
  · have hB_ge_c : (c n)⁻¹ ≤ B := le_trans (le_max_right _ _) hB_ge
    have hBinv_le : B⁻¹ ≤ c n := by
      simpa using inv_anti₀ (inv_pos.mpr (hc n)) hB_ge_c
    calc w τ < deriv w τ * B⁻¹ := hw_lt_ratio
      _ ≤ (1 / 4 : ℝ) * c n :=
          mul_le_mul hw_deriv_le hBinv_le (inv_nonneg.mpr hB_pos.le) (by norm_num)
      _ < c n := by linarith [hc n]
  · have hB_ge_K : 2 * K n ≤ B := le_trans (le_max_left _ _) hB_ge
    have hBinv_le : B⁻¹ ≤ (2 * K n)⁻¹ :=
      inv_anti₀ (by positivity) hB_ge_K
    calc K n * w τ < K n * (deriv w τ * B⁻¹) :=
          mul_lt_mul_of_pos_left hw_lt_ratio hK_pos
      _ ≤ K n * (deriv w τ * (2 * K n)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hBinv_le hw_deriv_pos.le) hK_pos.le
      _ = deriv w τ / 2 := by
          have hKne : K n ≠ 0 := hK_pos.ne'
          field_simp [hKne]
      _ < deriv w τ := half_lt_self hw_deriv_pos

/-! ### 5. Rescaled compatible chart and logarithmic deformation preservation -/

/-- Dyadic interval covering `(0, R]`: every `τ ∈ (0, R]` lies in
`[R 2^{-(n+1)}, R 2^{-n}]` for some `n : ℕ`. -/
lemma exists_dyadic_index_of_mem_Ioc {R τ : ℝ} (_hR : 0 < R) (hτ : τ ∈ Ioc (0 : ℝ) R) :
    ∃ n : ℕ, τ ∈ Icc (R * ((1 / 2 : ℝ) ^ (n + 1))) (R * ((1 / 2 : ℝ) ^ n)) := by
  classical
  have htend : Tendsto (fun n : ℕ => R * ((1 / 2 : ℝ) ^ (n + 1))) atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    simpa using h1.const_mul R
  have hex : ∃ n : ℕ, R * ((1 / 2 : ℝ) ^ (n + 1)) ≤ τ := by
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hτ.1)).exists
    exact ⟨n, le_of_lt hn⟩
  let n : ℕ := Nat.find hex
  have hn_low : R * ((1 / 2 : ℝ) ^ (n + 1)) ≤ τ := Nat.find_spec hex
  cases hnc : n with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · simpa [hnc] using hn_low
      · simpa using hτ.2
  | succ m =>
      have hm_lt : m < n := by omega
      have hnot : ¬ (R * ((1 / 2 : ℝ) ^ (m + 1)) ≤ τ) := Nat.find_min hex hm_lt
      refine ⟨m + 1, ?_, le_of_lt (lt_of_not_ge hnot)⟩
      simpa [hnc] using hn_low

/-- Local equality of `observerDeformationNorm4` when two metrics agree on a neighborhood of `q`. -/
lemma observerDeformationNorm4_congr_nhds {g₁ g₂ : Sym2Field4} {q : SpacetimePt4}
    (hev : g₁ =ᶠ[nhds q] g₂) :
    observerDeformationNorm4 g₁ q = observerDeformationNorm4 g₂ q := by
  have hpt : ∀ y, g₁ y = g₂ y →
      admSpatialBlock4 g₁ y = admSpatialBlock4 g₂ y ∧
      admShiftVec4 g₁ y = admShiftVec4 g₂ y ∧
      admLapseSq4 g₁ y = admLapseSq4 g₂ y ∧
      admLapse4 g₁ y = admLapse4 g₂ y ∧
      admObserverVec4 g₁ y = admObserverVec4 g₂ y ∧
      admObserverCovec4 g₁ y = admObserverCovec4 g₂ y ∧
      observerRiemannianMetric4 g₁ y = observerRiemannianMetric4 g₂ y ∧
      observerRiemannianInv4 g₁ y = observerRiemannianInv4 g₂ y := by
    intro y hy
    have hsp : admSpatialBlock4 g₁ y = admSpatialBlock4 g₂ y := by
      ext i j; simp [admSpatialBlock4, hy]
    have hts : admTimeSpaceVec4 g₁ y = admTimeSpaceVec4 g₂ y := by
      ext i; simp [admTimeSpaceVec4, hy]
    have hsh : admShiftVec4 g₁ y = admShiftVec4 g₂ y := by
      unfold admShiftVec4; rw [hsp, hts]
    have hlsq : admLapseSq4 g₁ y = admLapseSq4 g₂ y := by
      unfold admLapseSq4; rw [hsp, hsh, hy]
    have hlap : admLapse4 g₁ y = admLapse4 g₂ y := by
      unfold admLapse4; rw [hlsq]
    have hobs : admObserverVec4 g₁ y = admObserverVec4 g₂ y := by
      ext μ; simp [admObserverVec4, hlap, hsh]
    have hcov : admObserverCovec4 g₁ y = admObserverCovec4 g₂ y := by
      unfold admObserverCovec4; rw [hy, hobs]
    have hG : observerRiemannianMetric4 g₁ y = observerRiemannianMetric4 g₂ y := by
      ext α β; simp [observerRiemannianMetric4, hy, hcov]
    have hGinv : observerRiemannianInv4 g₁ y = observerRiemannianInv4 g₂ y := by
      ext α β; simp [observerRiemannianInv4, hy, hobs]
    exact ⟨hsp, hsh, hlsq, hlap, hobs, hcov, hG, hGinv⟩
  have hq_eq : g₁ q = g₂ q := hev.self_of_nhds
  obtain ⟨_, _, _, _, hobs_q, _, hG_q, hGinv_q⟩ := hpt q hq_eq
  have hΓ_q : ∀ μ α ν : Fin 4, christoffel4 g₁ q μ α ν = christoffel4 g₂ q μ α ν := by
    intro μ α ν
    unfold christoffel4
    rw [hq_eq]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    have hd1 : pderivE4 α (fun z => g₁ z ν σ) q = pderivE4 α (fun z => g₂ z ν σ) q :=
      pderivE4_eq_of_eventuallyEq α (hev.mono fun z hz => congrFun (congrFun hz ν) σ)
    have hd2 : pderivE4 ν (fun z => g₁ z α σ) q = pderivE4 ν (fun z => g₂ z α σ) q :=
      pderivE4_eq_of_eventuallyEq ν (hev.mono fun z hz => congrFun (congrFun hz α) σ)
    have hd3 : pderivE4 σ (fun z => g₁ z α ν) q = pderivE4 σ (fun z => g₂ z α ν) q :=
      pderivE4_eq_of_eventuallyEq σ (hev.mono fun z hz => congrFun (congrFun hz α) ν)
    rw [hd1, hd2, hd3]
  have hcovD_q : ∀ α μ : Fin 4,
      covDerivVec4 g₁ (admObserverVec4 g₁) q α μ =
        covDerivVec4 g₂ (admObserverVec4 g₂) q α μ := by
    intro α μ
    unfold covDerivVec4
    have hdT : pderivE4 α (fun z => admObserverVec4 g₁ z μ) q =
        pderivE4 α (fun z => admObserverVec4 g₂ z μ) q :=
      pderivE4_eq_of_eventuallyEq α (hev.mono fun z hz => congrFun (hpt z hz).2.2.2.2.1 μ)
    rw [hdT, hobs_q]
    simp_rw [hΓ_q]
  unfold observerDeformationNorm4 observerDeformationNormSq4
  rw [hG_q, hGinv_q]
  simp_rw [hcovD_q]

/-- Rescaled `OpenPartialHomeomorph M SpacetimePt4` obtained by composing a chart `e` on
`{q | q 0 < 0}` with `spatialRescale4 α⁻¹` (`symm = e.symm ∘ spatialRescale4 α`). -/
def rescaledChart4 {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M SpacetimePt4)
    (α : ℝ → ℝ) (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi (0 : ℝ)))
    (hα_pos : ∀ τ : ℝ, 0 < τ → 0 < α τ) :
    OpenPartialHomeomorph M SpacetimePt4 :=
  let S_neg : Set SpacetimePt4 := {q : SpacetimePt4 | q 0 < 0}
  let Ψ : SpacetimePt4 → SpacetimePt4 := spatialRescale4 α
  let Ψ_inv : SpacetimePt4 → SpacetimePt4 := spatialRescale4 (fun τ => (α τ)⁻¹)
  let U_orig : Set SpacetimePt4 := e.target ∩ S_neg
  let U_new : Set SpacetimePt4 := S_neg ∩ Ψ ⁻¹' U_orig
  let src' : Set M := e.source ∩ e ⁻¹' U_orig
  have hS_open : IsOpen S_neg := isOpen_lt (coordCLM4 0).continuous continuous_const
  have hU_orig_open : IsOpen U_orig := e.open_target.inter hS_open
  have hmaps_neg : MapsTo (fun q : SpacetimePt4 => -q 0) S_neg (Ioi (0 : ℝ)) :=
    fun q hq => neg_pos.mpr hq
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ S_neg :=
    contDiffOn_spacetimePt4_iff.mpr (contDiffOn_spatialRescale4 hα_cd hmaps_neg)
  have hα_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => (α τ)⁻¹) (Ioi (0 : ℝ)) :=
    hα_cd.inv fun τ hτ => (hα_pos τ hτ).ne'
  have hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv S_neg :=
    contDiffOn_spacetimePt4_iff.mpr (contDiffOn_spatialRescale4 hα_inv_cd hmaps_neg)
  have hU_new_open : IsOpen U_new :=
    hΨ_cd.continuousOn.isOpen_inter_preimage hS_open hU_orig_open
  have hsrc'_open : IsOpen src' :=
    e.continuousOn.isOpen_inter_preimage e.open_source hU_orig_open
  have hΨ_inv_Ψ : ∀ q ∈ S_neg, Ψ_inv (Ψ q) = q := fun q hq =>
    spatialRescale4_inv_comp (hα_pos (-q 0) (neg_pos.mpr hq)).ne'
  have hΨ_Ψ_inv : ∀ p ∈ S_neg, Ψ (Ψ_inv p) = p := by
    intro p hp
    dsimp only [Ψ, Ψ_inv]
    rw [spatialRescale4_comp]
    have hα_ne : α (-p 0) ≠ 0 := (hα_pos (-p 0) (neg_pos.mpr hp)).ne'
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [spatialRescale4_zero]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      rw [spatialRescale4_spatialIdx4, mul_inv_cancel₀ hα_ne, one_mul]
  { toFun := Ψ_inv ∘ e
    invFun := e.symm ∘ Ψ
    source := src'
    target := U_new
    map_source' := by
      intro x hx
      have hex : e x ∈ U_orig := hx.2
      have hneg : (Ψ_inv (e x)) 0 < 0 := by
        dsimp only [Ψ_inv]; rw [spatialRescale4_zero]; exact hex.2
      refine ⟨hneg, ?_⟩
      dsimp only [Function.comp_apply]
      rw [mem_preimage, hΨ_Ψ_inv (e x) hex.2]
      exact hex
    map_target' := by
      intro q hq
      have hΨq : Ψ q ∈ U_orig := hq.2
      refine ⟨e.map_target hΨq.1, ?_⟩
      dsimp only [Function.comp_apply]
      rw [mem_preimage, e.right_inv hΨq.1]
      exact hΨq
    left_inv' := by
      intro x hx
      dsimp only [Function.comp_apply]
      rw [hΨ_Ψ_inv (e x) hx.2.2, e.left_inv hx.1]
    right_inv' := by
      intro q hq
      dsimp only [Function.comp_apply]
      rw [e.right_inv hq.2.1, hΨ_inv_Ψ q hq.1]
    open_source := hsrc'_open
    open_target := hU_new_open
    continuousOn_toFun :=
      (hΨ_inv_cd.continuousOn.mono inter_subset_right).comp
        (e.continuousOn.mono inter_subset_left) fun x hx => hx.2
    continuousOn_invFun :=
      (e.continuousOn_symm.mono inter_subset_left).comp
        (hΨ_cd.continuousOn.mono inter_subset_left) fun q hq => hq.2 }

/-- `rescaledChart4 e α` is smoothly and orientation-preservingly compatible with `atlas` whenever
`e` is compatible with `atlas`, `α` is `C^∞` on `(0, ∞)`, and `0 < α τ` for `τ > 0`. -/
lemma isCompatibleOrientedChart4_rescaledChart4 {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M} {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 atlas e)
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi (0 : ℝ)))
    (hα_pos : ∀ τ : ℝ, 0 < τ → 0 < α τ) :
    IsCompatibleOrientedChart4 atlas (rescaledChart4 e α hα_cd hα_pos) := by
  let e' := rescaledChart4 e α hα_cd hα_pos
  let S_neg : Set SpacetimePt4 := {q : SpacetimePt4 | q 0 < 0}
  let Ψ : SpacetimePt4 → SpacetimePt4 := spatialRescale4 α
  let Ψ_inv : SpacetimePt4 → SpacetimePt4 := spatialRescale4 (fun τ => (α τ)⁻¹)
  have hS_open : IsOpen S_neg := isOpen_lt (coordCLM4 0).continuous continuous_const
  have hmaps_neg : MapsTo (fun q : SpacetimePt4 => -q 0) S_neg (Ioi (0 : ℝ)) :=
    fun q hq => neg_pos.mpr hq
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ S_neg :=
    contDiffOn_spacetimePt4_iff.mpr (contDiffOn_spatialRescale4 hα_cd hmaps_neg)
  have hα_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => (α τ)⁻¹) (Ioi (0 : ℝ)) :=
    hα_cd.inv fun τ hτ => (hα_pos τ hτ).ne'
  have hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv S_neg :=
    contDiffOn_spacetimePt4_iff.mpr (contDiffOn_spatialRescale4 hα_inv_cd hmaps_neg)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e₀ he₀
    have hcomp : e₀ ∘ e'.symm = (e₀ ∘ e.symm) ∘ Ψ := rfl
    rw [hcomp]
    refine (he.contDiff_to_atlas e₀ he₀).comp
      (hΨ_cd.mono (inter_subset_right.trans inter_subset_left)) ?_
    intro q hq
    exact ⟨hq.1, hq.2.2.1⟩
  · intro e₀ he₀ q hq
    have hcomp : e₀ ∘ e'.symm = (e₀ ∘ e.symm) ∘ Ψ := rfl
    rw [hcomp]
    have hq_neg : q ∈ S_neg := hq.2.1
    have hΨq_dom : Ψ q ∈ e.symm ⁻¹' e₀.source ∩ e.target := ⟨hq.1, hq.2.2.1⟩
    have hdom_open : IsOpen (e.symm ⁻¹' e₀.source ∩ e.target) := by
      have h1 := e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
      rwa [inter_comm] at h1
    have hdiff₁ : DifferentiableAt ℝ (e₀ ∘ e.symm) (Ψ q) :=
      ((he.contDiff_to_atlas e₀ he₀).contDiffAt (hdom_open.mem_nhds hΨq_dom)).differentiableAt
        (by simp)
    have hdiff₂ : DifferentiableAt ℝ Ψ q :=
      (hΨ_cd.contDiffAt (hS_open.mem_nhds hq_neg)).differentiableAt (by simp)
    have hα_diff : DifferentiableAt ℝ α (-q 0) :=
      (hα_cd.contDiffAt (isOpen_Ioi.mem_nhds (neg_pos.mpr hq_neg))).differentiableAt (by simp)
    rw [fderiv_comp q hdiff₁ hdiff₂]
    change 0 < LinearMap.det ((fderiv ℝ (e₀ ∘ e.symm) (Ψ q)).toLinearMap *
      (fderiv ℝ Ψ q).toLinearMap)
    rw [map_mul]
    have hdet₁ : 0 < LinearMap.det (fderiv ℝ (e₀ ∘ e.symm) (Ψ q)).toLinearMap :=
      he.orient_to_atlas e₀ he₀ (Ψ q) hΨq_dom
    have hdet₂ : 0 < LinearMap.det (fderiv ℝ Ψ q).toLinearMap := by
      rw [← jacMatrix4_det_eq_linearMap_det hdiff₂, jacMatrix4_spatialRescale4_det hα_diff]
      exact pow_pos (hα_pos (-q 0) (neg_pos.mpr hq_neg)) 3
    exact mul_pos hdet₁ hdet₂
  · intro e₀ he₀
    have hcomp : e' ∘ e₀.symm = Ψ_inv ∘ (e ∘ e₀.symm) := rfl
    rw [hcomp]
    have hsub_dom : e₀.symm ⁻¹' e'.source ∩ e₀.target ⊆ e₀.symm ⁻¹' e.source ∩ e₀.target :=
      fun y hy => ⟨hy.1.1, hy.2⟩
    refine hΨ_inv_cd.comp ((he.contDiff_from_atlas e₀ he₀).mono hsub_dom) ?_
    intro y hy
    exact hy.1.2.2
  · intro e₀ he₀ y hy
    have hcomp : e' ∘ e₀.symm = Ψ_inv ∘ (e ∘ e₀.symm) := rfl
    rw [hcomp]
    have hy_dom : y ∈ e₀.symm ⁻¹' e.source ∩ e₀.target := ⟨hy.1.1, hy.2⟩
    have hp_neg : (e ∘ e₀.symm) y ∈ S_neg := hy.1.2.2
    have hdom_open : IsOpen (e₀.symm ⁻¹' e.source ∩ e₀.target) := by
      have h1 := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
      rwa [inter_comm] at h1
    have hdiff₁ : DifferentiableAt ℝ Ψ_inv ((e ∘ e₀.symm) y) :=
      (hΨ_inv_cd.contDiffAt (hS_open.mem_nhds hp_neg)).differentiableAt (by simp)
    have hdiff₂ : DifferentiableAt ℝ (e ∘ e₀.symm) y :=
      ((he.contDiff_from_atlas e₀ he₀).contDiffAt (hdom_open.mem_nhds hy_dom)).differentiableAt
        (by simp)
    have hα_inv_diff : DifferentiableAt ℝ (fun τ => (α τ)⁻¹) (-((e ∘ e₀.symm) y) 0) :=
      (hα_inv_cd.contDiffAt (isOpen_Ioi.mem_nhds (neg_pos.mpr hp_neg))).differentiableAt (by simp)
    rw [fderiv_comp y hdiff₁ hdiff₂]
    change 0 < LinearMap.det ((fderiv ℝ Ψ_inv ((e ∘ e₀.symm) y)).toLinearMap *
      (fderiv ℝ (e ∘ e₀.symm) y).toLinearMap)
    rw [map_mul]
    have hdet₁ : 0 < LinearMap.det (fderiv ℝ Ψ_inv ((e ∘ e₀.symm) y)).toLinearMap := by
      rw [← jacMatrix4_det_eq_linearMap_det hdiff₁, jacMatrix4_spatialRescale4_det hα_inv_diff]
      exact pow_pos (inv_pos.mpr (hα_pos _ (neg_pos.mpr hp_neg))) 3
    have hdet₂ : 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) y).toLinearMap :=
      he.orient_from_atlas e₀ he₀ y hy_dom
    exact mul_pos hdet₁ hdet₂

/-- **Logarithmic Deformation Smallness Invariance under `H'(t) ≤ H(t) + 1`**:
Adding `+1` to `windowDeformationMax4` on `[-R, 0)` adds at most `O(R²)` to
`∫_r^R τ H(-τ)² dτ`, leaving `HasSmallLogDeformationAvg4 dev R · ε` valid at the **exact same**
threshold `ε > 0`. -/
lemma hasSmallLogDeformationAvg4_of_le_add_one {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ Λ' ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {Φ Φ' : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (W' : ShrinkingVacuumEndWindow4 dev R Λ' Φ')
    (hH_le : ∀ t ∈ Ico (-R) (0 : ℝ),
      windowDeformationMax4 dev Φ' t ≤ windowDeformationMax4 dev Φ t + 1)
    (hsmall : HasSmallLogDeformationAvg4 dev R Φ ε) :
    HasSmallLogDeformationAvg4 dev R Φ' ε := by
  rcases hsmall with ⟨θ, hθ_lt, r₀, hr₀_pos, hr₀_le, hbound⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  let θ₁ : ℝ := max θ 0
  have hθ₁_nonneg : 0 ≤ θ₁ := le_max_right θ 0
  have hθ₁_lt : θ₁ < ε ^ 2 := max_lt hθ_lt hε2_pos
  let θ₂ : ℝ := (θ₁ + ε ^ 2) / 2
  have hθ₁_lt_θ₂ : θ₁ < θ₂ := by dsimp [θ₂]; linarith
  have hθ₂_lt : θ₂ < ε ^ 2 := by dsimp [θ₂]; linarith
  let θ₃ : ℝ := (θ₂ + ε ^ 2) / 2
  have hθ₂_lt_θ₃ : θ₂ < θ₃ := by dsimp [θ₃]; linarith
  have hθ₃_lt : θ₃ < ε ^ 2 := by dsimp [θ₃]; linarith
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * θ₁ ≤ θ₂ := by
    by_cases h0 : θ₁ = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [h0, mul_zero]; linarith
    · have hθ₁_pos : 0 < θ₁ := lt_of_le_of_ne hθ₁_nonneg (Ne.symm h0)
      refine ⟨(θ₂ - θ₁) / (2 * θ₁), div_pos (by linarith) (by positivity), ?_⟩
      have hne : θ₁ ≠ 0 := hθ₁_pos.ne'
      have hcalc : (1 + (θ₂ - θ₁) / (2 * θ₁)) * θ₁ = (θ₁ + θ₂) / 2 := by
        field_simp [hne]; ring
      rw [hcalc]
      linarith
  obtain ⟨δ, hδ_pos, hδ_θ⟩ := hex_δ
  let C_add : ℝ := (1 + δ⁻¹) * (R ^ 2 / 2)
  have hC_pos : 0 < C_add := mul_pos (by positivity) (by positivity)
  let r₁ : ℝ := min r₀ (R * Real.exp (- C_add / (θ₃ - θ₂)))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (mul_pos hR (Real.exp_pos _))
  have hr₁_le_R : r₁ ≤ R := le_trans (min_le_left _ _) hr₀_le
  refine ⟨θ₃, hθ₃_lt, r₁, hr₁_pos, hr₁_le_R, ?_⟩
  intro r hr_pos hr_lt
  have hr_lt_r₀ : r < r₀ := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt_exp : r < R * Real.exp (- C_add / (θ₃ - θ₂)) :=
    lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hr_lt_R : r < R := lt_of_lt_of_le hr_lt_r₀ hr₀_le
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)
  obtain ⟨_, hH_nonneg, hint⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_lt_R.le
  obtain ⟨_, hH'_nonneg, hint'⟩ := continuousOn_windowDeformationMax4 dev W' hr_pos hr_lt_R.le
  have hpt_le : ∀ τ ∈ Icc r R,
      τ * (windowDeformationMax4 dev Φ' (-τ)) ^ 2 ≤
        (1 + δ) * (τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) + (1 + δ⁻¹) * τ := by
    intro τ hτ
    have ht_mem : -τ ∈ Icc (-R) (-r) := ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩
    have ht_Ico : -τ ∈ Ico (-R) (0 : ℝ) := ⟨ht_mem.1, by linarith [ht_mem.2, hr_pos]⟩
    have ha_nonneg : 0 ≤ windowDeformationMax4 dev Φ' (-τ) := hH'_nonneg (-τ) ht_mem
    have ha_le : windowDeformationMax4 dev Φ' (-τ) ≤ windowDeformationMax4 dev Φ (-τ) + 1 :=
      hH_le (-τ) ht_Ico
    have hb_nonneg : 0 ≤ windowDeformationMax4 dev Φ (-τ) := hH_nonneg (-τ) ht_mem
    have hsq_le1 : (windowDeformationMax4 dev Φ' (-τ)) ^ 2 ≤
        (windowDeformationMax4 dev Φ (-τ) + 1) ^ 2 :=
      pow_le_pow_left₀ ha_nonneg ha_le 2
    let b := windowDeformationMax4 dev Φ (-τ)
    have hsq_young : (b + 1) ^ 2 ≤ (1 + δ) * b ^ 2 + (1 + δ⁻¹) := by
      have hid : ((1 + δ) * b ^ 2 + (1 + δ⁻¹)) - (b + 1) ^ 2 = δ * (b - δ⁻¹) ^ 2 := by
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        field_simp [hδ_ne]; ring
      have hnn : 0 ≤ δ * (b - δ⁻¹) ^ 2 := mul_nonneg hδ_pos.le (sq_nonneg _)
      linarith
    have hsq_tot : (windowDeformationMax4 dev Φ' (-τ)) ^ 2 ≤ (1 + δ) * b ^ 2 + (1 + δ⁻¹) :=
      le_trans hsq_le1 hsq_young
    have hτ_nonneg : 0 ≤ τ := le_trans hr_pos.le hτ.1
    calc τ * (windowDeformationMax4 dev Φ' (-τ)) ^ 2
        ≤ τ * ((1 + δ) * b ^ 2 + (1 + δ⁻¹)) := mul_le_mul_of_nonneg_left hsq_tot hτ_nonneg
      _ = (1 + δ) * (τ * b ^ 2) + (1 + δ⁻¹) * τ := by ring
  have hint_id_fn : IntervalIntegrable (fun τ : ℝ => τ) volume r R :=
    continuous_id'.continuousOn.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun τ : ℝ => (1 + δ) * (τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) + (1 + δ⁻¹) * τ)
      volume r R :=
    (hint.const_mul (1 + δ)).add (hint_id_fn.const_mul (1 + δ⁻¹))
  have hint_le := intervalIntegral.integral_mono_on hr_lt_R.le hint' hint_rhs hpt_le
  rw [intervalIntegral.integral_add (hint.const_mul (1 + δ)) (hint_id_fn.const_mul (1 + δ⁻¹)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have hint_id : ∫ τ in r..R, τ = (R ^ 2 - r ^ 2) / 2 := by
    have hd : ∀ x ∈ Set.uIcc r R, HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      simpa [show ((2 : ℕ) * x ^ (2 - 1)) / (2 : ℝ) = x by push_cast; ring] using
        h1.div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_id_fn]
    ring
  have hlin_le : (1 + δ⁻¹) * (∫ τ in r..R, τ) ≤ C_add := by
    rw [hint_id]
    dsimp [C_add]
    have h1 : (R ^ 2 - r ^ 2) / 2 ≤ R ^ 2 / 2 := by nlinarith [sq_nonneg r]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmain_le : (1 + δ) * (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) ≤
      θ₂ * Real.log (R / r) := by
    have h1 : (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) ≤
        θ₁ * Real.log (R / r) := by
      calc (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2)
          ≤ θ * Real.log (R / r) := hbound r hr_pos hr_lt_r₀
        _ ≤ θ₁ * Real.log (R / r) :=
            mul_le_mul_of_nonneg_right (le_max_left θ 0) hlog_pos.le
    calc (1 + δ) * (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2)
        ≤ (1 + δ) * (θ₁ * Real.log (R / r)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 + δ) * θ₁) * Real.log (R / r) := by ring
      _ ≤ θ₂ * Real.log (R / r) := mul_le_mul_of_nonneg_right hδ_θ hlog_pos.le
  have hC_lt_log : C_add < (θ₃ - θ₂) * Real.log (R / r) := by
    have hdiff_pos : 0 < θ₃ - θ₂ := sub_pos.mpr hθ₂_lt_θ₃
    rw [mul_comm (θ₃ - θ₂), ← div_lt_iff₀ hdiff_pos, Real.lt_log_iff_exp_lt (div_pos hR hr_pos)]
    have hrew : Real.exp (- C_add / (θ₃ - θ₂)) = (Real.exp (C_add / (θ₃ - θ₂)))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hrew] at hr_lt_exp
    have hexp_pos : 0 < Real.exp (C_add / (θ₃ - θ₂)) := Real.exp_pos _
    rw [lt_div_iff₀ hr_pos]
    have hmul := (lt_mul_inv_iff₀ hexp_pos).mp hr_lt_exp
    linarith
  linarith

/-! ### 6. Main Stage I.1 Collar Reduction to `StrictlyOutflowingWindow4` -/

/-- **Stage I.1 Vanishing-Collar Enlargement Theorem**:
Every admissible shrinking-cone window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`Λ ≥ 2`, `R > 0`)
admits a smooth (`C^∞` on `(0, ∞)`) strictly expanding spatial rescaling factor `α(τ) = 1 + w(τ)/τ`
(`1 < α(τ) ≤ 5 / 4` on `(0, R]`) such that `Φ' = Φ ∘ spatialRescale4 α` is a
`StrictlyOutflowingWindow4 dev R (4 * Λ) Φ'` preserving `HasSmallLogDeformationAvg4` at the **same**
`ε > 0` and transferring uniform endpoint convergence as `t ↑ 0` directly back to `Φ`. -/
theorem exists_strictlyOutflowingWindow4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    ∃ (α : ℝ → ℝ) (_W' : StrictlyOutflowingWindow4 dev R (4 * Λ) (Φ ∘ spatialRescale4 α)),
      ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi (0 : ℝ)) ∧
      (∀ τ : ℝ, 0 < τ → 1 < α τ) ∧
      (∀ τ ∈ Ioc (0 : ℝ) R, α τ ≤ 5 / 4) ∧
      (∀ ε : ℝ, 0 < ε →
        HasSmallLogDeformationAvg4 dev R Φ ε →
        HasSmallLogDeformationAvg4 dev R (Φ ∘ spatialRescale4 α) ε) ∧
      (∀ p : M,
        (∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
          ∀ q' ∈ shrinkingCone4 R, -a < q' 0 → (Φ ∘ spatialRescale4 α) q' ∈ O) →
        (∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
          ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O)) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  choose c K hc_pos hc_cap hK_ge hc_target hc_bounds hc_lip using
    fun n : ℕ => exists_dyadic_collar_margin_and_lipschitz4 dev hR hΛ W n
  obtain ⟨w, hw_cd, hw_pos_deriv, hw_dyadic⟩ :=
    exists_smooth_exterior_collar4 hR hc_pos hK_ge
  let α : ℝ → ℝ := fun τ => 1 + w τ / τ
  have hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi (0 : ℝ)) :=
    contDiffOn_const.add (hw_cd.div contDiffOn_id fun τ hτ => (mem_Ioi.mp hτ).ne')
  have hα_gt_one : ∀ τ : ℝ, 0 < τ → 1 < α τ := fun τ hτ => by
    dsimp [α]; linarith [div_pos (hw_pos_deriv τ hτ).1 hτ]
  have hα_pos : ∀ τ : ℝ, 0 < τ → 0 < α τ := fun τ hτ =>
    lt_trans zero_lt_one (hα_gt_one τ hτ)
  have hα_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ α τ := fun τ hτ =>
    (hα_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).differentiableAt (by simp)
  have hw_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ w τ := fun τ hτ =>
    (hw_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).differentiableAt (by simp)
  have hα_deriv_id : ∀ τ : ℝ, 0 < τ →
      deriv α τ = (deriv w τ - w τ / τ) / τ ∧ α τ + τ * deriv α τ = 1 + deriv w τ := by
    intro τ hτ
    have hne : τ ≠ 0 := hτ.ne'
    have hd_prod : HasDerivAt (fun s : ℝ => s * α s) (1 * α τ + τ * deriv α τ) τ :=
      (hasDerivAt_id τ).mul (hα_diff τ hτ).hasDerivAt
    have hd_rhs : HasDerivAt (fun s : ℝ => s + w s) (1 + deriv w τ) τ :=
      (hasDerivAt_id τ).add (hw_diff τ hτ).hasDerivAt
    have hev : (fun s : ℝ => s * α s) =ᶠ[nhds τ] (fun s : ℝ => s + w s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with s hs
      have hs_ne : s ≠ 0 := (mem_Ioi.mp hs).ne'
      dsimp [α]; field_simp [hs_ne]
    have hlin_eq : α τ + τ * deriv α τ = 1 + deriv w τ := by
      have h1 := (hd_prod.congr_of_eventuallyEq hev.symm).unique hd_rhs
      linarith
    refine ⟨?_, hlin_eq⟩
    have h2 : τ * deriv α τ = deriv w τ - w τ / τ := by
      dsimp [α] at hlin_eq; linarith
    rw [eq_div_iff hne]
    linarith
  have hα_Ioc_bounds : ∀ τ ∈ Ioc (0 : ℝ) R,
      w τ ≤ τ / 4 ∧ α τ ≤ 5 / 4 ∧ |deriv α τ| * τ ≤ 1 / 4 := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_dyadic_index_of_mem_Ioc hR hτ
    have hw_lt_cn : w τ < c n := (hw_dyadic n τ hn).1
    have hcn_le : c n ≤ R * ((1 / 2 : ℝ) ^ (n + 3)) :=
      le_trans (hc_cap n) (min_le_left _ _)
    have hpow_rel : R * ((1 / 2 : ℝ) ^ (n + 3)) = (1 / 4 : ℝ) * (R * ((1 / 2 : ℝ) ^ (n + 1))) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; norm_num; ring
    have hw_le_q : w τ ≤ τ / 4 := by linarith [hn.1]
    have hw_div_le : w τ / τ ≤ 1 / 4 := by
      rw [div_le_iff₀ hτ.1]; linarith
    have hw_pos : 0 < w τ := (hw_pos_deriv τ hτ.1).1
    have hdw_pos : 0 < deriv w τ := (hw_pos_deriv τ hτ.1).2.1
    have hdw_le : deriv w τ ≤ 1 / 4 := (hw_pos_deriv τ hτ.1).2.2
    have hα_le : α τ ≤ 5 / 4 := by dsimp [α]; linarith
    have hdα_eq := (hα_deriv_id τ hτ.1).1
    have hdα_mul : |deriv α τ| * τ = |deriv w τ - w τ / τ| := by
      rw [hdα_eq, abs_div, abs_of_pos hτ.1, div_mul_cancel₀ _ hτ.1.ne']
    have habs_le : |deriv w τ - w τ / τ| ≤ 1 / 4 := by
      rw [abs_le]
      have hdiv_pos : 0 < w τ / τ := div_pos hw_pos hτ.1
      constructor <;> linarith
    exact ⟨hw_le_q, hα_le, by rw [hdα_mul]; exact habs_le⟩
  let Ψ := spatialRescale4 α
  let Φ' := Φ ∘ Ψ
  let g4 := dev.pullbackMetric Φ
  let g' := dev.pullbackMetric Φ'
  let chart' := rescaledChart4 W.chart α hα_cd hα_pos
  have hcompat' : IsCompatibleOrientedChart4 dev.atlas chart' :=
    isCompatibleOrientedChart4_rescaledChart4 W.compatible_chart hα_cd hα_pos
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hg4_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p μ ν) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hvac : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  -- Every `q ∈ shrinkingCone4 R` maps under `Ψ` into `dyadicThickSlab4 R n (c n) ⊆ W.chart.target`.
  have hcone_dyadic : ∀ q ∈ shrinkingCone4 R,
      ∃ n : ℕ, -q 0 ∈ Icc (R * ((1 / 2 : ℝ) ^ (n + 1))) (R * ((1 / 2 : ℝ) ^ n)) ∧
        Ψ q ∈ dyadicThickSlab4 R n (c n) := by
    intro q hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨n, hn⟩ := exists_dyadic_index_of_mem_Ioc hR hτ_Ioc
    refine ⟨n, hn, ?_, ?_, ?_⟩
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; linarith [hn.2]
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; linarith [hn.1]
    · dsimp only [Ψ]
      rw [spatialPart4_spatialRescale4, spatialRescale4_zero, norm_smul,
          Real.norm_of_nonneg (hα_pos (-q 0) hτ_Ioc.1).le]
      have h1 : α (-q 0) * ‖spatialPart4 q‖ ≤ α (-q 0) * (-q 0) :=
        mul_le_mul_of_nonneg_left hq.2.2 (hα_pos (-q 0) hτ_Ioc.1).le
      have h2 : α (-q 0) * (-q 0) = -q 0 + w (-q 0) := by
        have hq0_ne : q 0 ≠ 0 := neg_ne_zero.mp hτ_Ioc.1.ne'
        dsimp [α]; field_simp [hq0_ne]; ring
      have hw_lt : w (-q 0) < c n := (hw_dyadic n (-q 0) hn).1
      linarith
  have hcone_sub_target' : shrinkingCone4 R ⊆ chart'.target := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hΨq_t : Ψ q ∈ W.chart.target := hc_target n hΨq_th
    have hΨq_neg : (Ψ q) 0 < 0 := by dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq.2.1
    exact ⟨hq.2.1, hΨq_t, hΨq_neg⟩
  have heq_symm' : ∀ q ∈ chart'.target, Φ' q = chart'.symm q := by
    intro q hq
    dsimp [Φ', chart', rescaledChart4]
    exact W.eq_symm_on_target (Ψ q) hq.2.1
  -- Base margin `δ'_base := W.δ_base / 4` maps into `coneBaseMargin4 R W.δ_base`.
  let δ'_base : ℝ := W.δ_base / 4
  have hδ'_pos : 0 < δ'_base := by dsimp [δ'_base]; linarith [W.δ_base_pos]
  have hbase_maps : MapsTo Ψ (coneBaseMargin4 R δ'_base) (coneBaseMargin4 R W.δ_base) := by
    intro q hq
    have hR_Icc0 : R ∈ Icc (R * ((1 / 2 : ℝ) ^ (0 + 1))) (R * ((1 / 2 : ℝ) ^ 0)) := by
      simp; linarith
    have hwR_lt : w R < c 0 := (hw_dyadic 0 R hR_Icc0).1
    have hc0_le : c 0 ≤ W.δ_base / 4 := le_trans (hc_cap 0) (min_le_right _ _)
    have hαR_le : α R ≤ 5 / 4 := (hα_Ioc_bounds R ⟨hR, le_rfl⟩).2.1
    refine ⟨?_, ?_⟩
    · dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq.1
    · dsimp only [Ψ]
      rw [spatialPart4_spatialRescale4, hq.1, neg_neg, norm_smul,
          Real.norm_of_nonneg (hα_pos R hR).le]
      have h1 : α R * ‖spatialPart4 q‖ ≤ α R * (R + δ'_base) :=
        mul_le_mul_of_nonneg_left hq.2 (hα_pos R hR).le
      have h2 : α R * R = R + w R := by dsimp [α]; field_simp [hR.ne']
      have h3 : α R * (R + δ'_base) = α R * R + α R * δ'_base := by ring
      dsimp [δ'_base] at h1 h3
      nlinarith [W.δ_base_pos]
  have hbase_sub_target' : coneBaseMargin4 R δ'_base ⊆ chart'.target := by
    intro q hq
    have hq_neg : q 0 < 0 := by rw [hq.1]; linarith
    have hΨq_neg : (Ψ q) 0 < 0 := by dsimp only [Ψ]; rw [spatialRescale4_zero]; exact hq_neg
    exact ⟨hq_neg, W.base_subset_target (hbase_maps hq), hΨq_neg⟩
  have hbase_acausal' : IsAcausalSet4 dev (Φ' '' coneBaseMargin4 R δ'_base) := by
    intro p₁ hp₁ p₂ hp₂
    rcases hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases hp₂ with ⟨q₂, hq₂, rfl⟩
    exact W.base_acausal (Φ (Ψ q₁)) ⟨Ψ q₁, hbase_maps hq₁, rfl⟩
      (Φ (Ψ q₂)) ⟨Ψ q₂, hbase_maps hq₂, rfl⟩
  have hbase_future' : ∀ q ∈ coneBaseMargin4 R δ'_base,
      inCausalFutureOfSet4 dev dev.cauchySlice (Φ' q) :=
    fun q hq => W.base_in_causal_future (Ψ q) (hbase_maps hq)
  -- Metric pullback representation `g' q = pullbackSym2Field4 g4 Ψ q` on `chart'.target`.
  have hg'_eq_on_target : ∀ q ∈ chart'.target, g' q = pullbackSym2Field4 g4 Ψ q := by
    intro q hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff (-q 0) hτ_pos)
    exact pullbackMetric_comp_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target hq.2.1 hΨ_diff
  -- ADM and time-orientation bounds on `shrinkingCone4 R` at scale `4 * Λ`.
  have ht_fut' : ∀ q ∈ shrinkingCone4 R,
      dev.pullbackTimePairing Φ' q (admObserverVec4 g' q) < 0 := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff (-q 0) hτ_pos)
    obtain ⟨hh_pos_p, hn_low_p, _, _, _, hpr_p, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hn_pos_p : 0 < admLapse4 g4 (Ψ q) := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hn_low_p
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hT'_eq : admObserverVec4 g' q = admObserverVec4 (pullbackSym2Field4 g4 Ψ) q := by
      have hg'q := hg'_eq_on_target q hq_t
      have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
        ext i j; simp [admSpatialBlock4, hg'q]
      have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
        ext i; simp [admTimeSpaceVec4, hg'q]
      have hsh : admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admShiftVec4; rw [hsp, hts]
      have hlsq : admLapseSq4 g' q = admLapseSq4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admLapseSq4; rw [hsp, hsh, hg'q]
      have hlap : admLapse4 g' q = admLapse4 (pullbackSym2Field4 g4 Ψ) q := by
        unfold admLapse4; rw [hlsq]
      ext μ; simp [admObserverVec4, hlap, hsh]
    rw [pullbackTimePairing_comp_of_compatible dev W.compatible_chart
          hU_open Subset.rfl W.eq_symm_on_target hq_t.2.1 hΨ_diff,
        hT'_eq, hadm.2.2.2.2.2 hn_pos_p]
    exact hpr_p
  have hspatial_posDef' : ∀ q ∈ shrinkingCone4 R, (admSpatialBlock4 g' q).PosDef := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) (hc_bounds n (Ψ q) hΨq_th).1
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'_eq_on_target q hq_t]
    rw [hsp]; exact hadm.2.1
  have hlapse_bounds' : ∀ q ∈ shrinkingCone4 R,
      0 ≤ admLapseSq4 g' q ∧ (4 * Λ)⁻¹ ≤ admLapse4 g' q ∧ admLapse4 g' q ≤ 4 * Λ := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    obtain ⟨hh_pos_p, hn_low_p, hn_high_p, _, _, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_pos)
      (hα_pos (-q 0) hτ_pos) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hg'q := hg'_eq_on_target q hq_t
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'q]
    have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i; simp [admTimeSpaceVec4, hg'q]
    have hsh : admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
      unfold admShiftVec4; rw [hsp, hts]
    have hlsq : admLapseSq4 g' q = admLapseSq4 g4 (Ψ q) := by
      calc admLapseSq4 g' q = admLapseSq4 (pullbackSym2Field4 g4 Ψ) q := by
            unfold admLapseSq4; rw [hsp, hsh, hg'q]
        _ = admLapseSq4 g4 (Ψ q) := hadm.2.2.2.1
    have hlap : admLapse4 g' q = admLapse4 g4 (Ψ q) := by
      unfold admLapse4; rw [hlsq]
    have hsq_pos_p := (admLapse_pos_and_differentiableAt_admObserverVec4 hU_open
      (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian hq_t.2.1 hh_pos_p.det_pos).1
    have h4_le_2 : (4 * Λ)⁻¹ ≤ (2 * Λ)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [hlsq, hlap]
    exact ⟨hsq_pos_p.le, le_trans h4_le_2 hn_low_p, by linarith⟩
  have hspatial_bounds' : ∀ q ∈ shrinkingCone4 R, ∀ v : Vec3,
      (4 * Λ)⁻¹ * ‖v‖ ^ 2 ≤
        dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) ∧
      dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) ≤
        (4 * Λ) * ‖v‖ ^ 2 := by
    intro q hq v
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨hh_pos_p, _, _, hh_quad_p, _, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_Ioc.1)
      (hα_pos (-q 0) hτ_Ioc.1) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hsp : admSpatialBlock4 g' q =
        (α (-q 0)) ^ 2 • admSpatialBlock4 g4 (Ψ q) := by
      calc admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
            ext i j; simp [admSpatialBlock4, hg'_eq_on_target q hq_t]
        _ = (α (-q 0)) ^ 2 • admSpatialBlock4 g4 (Ψ q) := hadm.1
    have hquad_scale :
        dotProduct (fun i => v i) ((admSpatialBlock4 g' q).mulVec (fun i => v i)) =
          (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) := by
      rw [hsp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad_scale]
    have hα_gt1 : 1 < α (-q 0) := hα_gt_one (-q 0) hτ_Ioc.1
    have hα_le : α (-q 0) ≤ 5 / 4 := (hα_Ioc_bounds (-q 0) hτ_Ioc).2.1
    have hα2_ge1 : 1 ≤ (α (-q 0)) ^ 2 := by nlinarith
    have hα2_le2 : (α (-q 0)) ^ 2 ≤ 2 := by nlinarith
    obtain ⟨hlow_p, hhigh_p⟩ := hh_quad_p v
    have h4_le_2 : (4 * Λ)⁻¹ ≤ (2 * Λ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine ⟨?_, ?_⟩
    · calc (4 * Λ)⁻¹ * ‖v‖ ^ 2
          ≤ (2 * Λ)⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h4_le_2 (sq_nonneg _)
        _ ≤ 1 * dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) := by
            simpa using hlow_p
        _ ≤ (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i)) :=
          mul_le_mul_of_nonneg_right hα2_ge1
            (le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hlow_p)
    · calc (α (-q 0)) ^ 2 *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 (Ψ q)).mulVec (fun i => v i))
          ≤ 2 * ((2 * Λ) * ‖v‖ ^ 2) :=
            mul_le_mul hα2_le2 hhigh_p
              (le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hlow_p) (by norm_num)
        _ = (4 * Λ) * ‖v‖ ^ 2 := by ring
  have hshift_le' : ∀ q ∈ shrinkingCone4 R, ‖admShiftVec4 g' q‖ ≤ 4 * Λ := by
    intro q hq
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    have hτ_Ioc : -q 0 ∈ Ioc (0 : ℝ) R := ⟨neg_pos.mpr hq.2.1, by linarith [hq.1]⟩
    obtain ⟨hh_pos_p, _, _, _, hsh_p, _, _⟩ := hc_bounds n (Ψ q) hΨq_th
    have hadm := adm_spatialRescale4_pullback g4 (hα_diff (-q 0) hτ_Ioc.1)
      (hα_pos (-q 0) hτ_Ioc.1) (hvac.lorentzian.symm (Ψ q) hq_t.2.1) hh_pos_p
    have hg'q := hg'_eq_on_target q hq_t
    have hsp : admSpatialBlock4 g' q = admSpatialBlock4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i j; simp [admSpatialBlock4, hg'q]
    have hts : admTimeSpaceVec4 g' q = admTimeSpaceVec4 (pullbackSym2Field4 g4 Ψ) q := by
      ext i; simp [admTimeSpaceVec4, hg'q]
    have hsh_eq : admShiftVec4 g' q =
        (α (-q 0))⁻¹ • (admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q) := by
      calc admShiftVec4 g' q = admShiftVec4 (pullbackSym2Field4 g4 Ψ) q := by
            unfold admShiftVec4; rw [hsp, hts]
        _ = _ := hadm.2.2.1
    rw [hsh_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hα_pos (-q 0) hτ_Ioc.1).le)]
    have hα_inv_le : (α (-q 0))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hα_gt_one (-q 0) hτ_Ioc.1).le
    have htri : ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖ ≤
        ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * (-q 0) := by
      calc ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖
          ≤ ‖admShiftVec4 g4 (Ψ q)‖ + ‖deriv α (-q 0) • spatialPart4 q‖ := norm_sub_le _ _
        _ = ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * ‖spatialPart4 q‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖admShiftVec4 g4 (Ψ q)‖ + |deriv α (-q 0)| * (-q 0) := by
            linarith [mul_le_mul_of_nonneg_left hq.2.2 (abs_nonneg (deriv α (-q 0)))]
    have hdα_le : |deriv α (-q 0)| * (-q 0) ≤ 1 / 4 := (hα_Ioc_bounds (-q 0) hτ_Ioc).2.2
    calc (α (-q 0))⁻¹ * ‖admShiftVec4 g4 (Ψ q) - deriv α (-q 0) • spatialPart4 q‖
        ≤ 1 * (2 * Λ + 1 / 4) :=
          mul_le_mul hα_inv_le (by linarith [hsh_p, htri, hdα_le]) (norm_nonneg _) zero_le_one
      _ ≤ 4 * Λ := by linarith [hΛ]
  -- Pointwise strict lateral outflow on `‖spatialPart4 q‖ = -q 0`.
  have hstrict_outflow' :
      ∀ q ∈ shrinkingCone4 R, ‖spatialPart4 q‖ = -q 0 →
        ∀ V' : Fin 4 → ℝ,
          dotProduct V' ((g' q).mulVec V') ≤ 0 →
          dev.pullbackTimePairing Φ' q V' < 0 →
          0 < V' 0 + ∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * V' (spatialIdx4 i) := by
    intro q hq hlat V' hV'_causal hV'_fut
    obtain ⟨n, hn_Icc, hΨq_th⟩ := hcone_dyadic q hq
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq
    let τ : ℝ := -q 0
    have hτ_pos : 0 < τ := neg_pos.mpr hq.2.1
    have hΨ_diff : DifferentiableAt ℝ Ψ q :=
      differentiableAt_spatialRescale4 (hα_diff τ hτ_pos)
    let p := Ψ q
    have hp_U : p ∈ W.chart.target := hq_t.2.1
    obtain ⟨hh_pos_p, hn_low_p, _, _, _, hpr_p, _⟩ := hc_bounds n p hΨq_th
    have hn_pos_p : 0 < admLapse4 g4 p := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hn_low_p
    have hsq_pos_p := (admLapse_pos_and_differentiableAt_admObserverVec4 hU_open
      (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian hp_U hh_pos_p.det_pos).1
    let V : Fin 4 → ℝ := (jacMatrix4 Ψ q).mulVec V'
    have hV_causal : dotProduct V ((g4 p).mulVec V) ≤ 0 := by
      have hg'q : g' q = (jacMatrix4 Ψ q)ᵀ * g4 p * jacMatrix4 Ψ q := by
        rw [hg'_eq_on_target q hq_t, pullbackSym2Field4_eq_matrix_mul]
      have hquad_eq : dotProduct V' ((g' q).mulVec V') = dotProduct V ((g4 p).mulVec V) := by
        rw [hg'q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        dsimp only [V]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      linarith
    have hV_fut : dev.pullbackTimePairing Φ p V < 0 := by
      have hcomp_pair := pullbackTimePairing_comp_of_compatible dev W.compatible_chart
        hU_open Subset.rfl W.eq_symm_on_target hp_U hΨ_diff V'
      dsimp only [Φ', p, V] at hV'_fut hcomp_pair ⊢
      linarith
    have hV0_pos : 0 < V 0 :=
      (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
        hU_open Subset.rfl W.eq_symm_on_target hp_U hh_pos_p hpr_p hV_causal).mp hV_fut
    obtain ⟨hJ00, hJ0j, hJi0, hJij⟩ := jacMatrix4_spatialRescale4 (q := q) (hα_diff τ hτ_pos)
    have hV0_eq : V 0 = V' 0 := by
      dsimp only [V]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [hs1, hs2, hs3, hJ00, hJ0j 0, hJ0j 1, hJ0j 2]
      ring
    have hVi_eq : ∀ i : Fin 3,
        V (spatialIdx4 i) =
          -(deriv α τ) * (q (spatialIdx4 i)) * V' 0 + α τ * V' (spatialIdx4 i) := by
      intro i
      dsimp only [V]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [hs1, hs2, hs3, hJi0 i, hJij i 0, hJij i 1, hJij i 2]
      dsimp only [τ]
      fin_cases i <;> simp
    have hsp_q_ne : spatialPart4 q ≠ 0 := norm_pos_iff.mp (by rw [hlat]; exact hτ_pos)
    have hsp_p_ne : spatialPart4 p ≠ 0 := by
      dsimp [p, Ψ]
      rw [spatialPart4_spatialRescale4]
      exact smul_ne_zero (hα_pos τ hτ_pos).ne' hsp_q_ne
    obtain ⟨hom_sq, _⟩ := sum_sq_dirRadial4 hsp_q_ne
    have hdir_pq : dirRadial4 p = dirRadial4 q := dirRadial4_spatialRescale4 (hα_pos τ hτ_pos)
    have hqi_eq : ∀ i : Fin 3, q (spatialIdx4 i) = τ * dirRadial4 q i := by
      intro i
      unfold dirRadial4
      rw [hlat]
      change q (spatialIdx4 i) = τ * (q (spatialIdx4 i) / τ)
      field_simp [hτ_pos.ne']
    have hout_id :
        α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) =
          deriv w τ * V 0 + (V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i)) := by
      rw [hdir_pq, hV0_eq]
      simp_rw [hVi_eq, hqi_eq]
      have hα_rel : α τ + τ * deriv α τ = 1 + deriv w τ := (hα_deriv_id τ hτ_pos).2
      have h1 : ∑ i : Fin 3, dirRadial4 q i *
          (-(deriv α τ) * (τ * dirRadial4 q i) * V' 0 + α τ * V' (spatialIdx4 i)) =
          -(τ * deriv α τ * V' 0) * (∑ i : Fin 3, (dirRadial4 q i) ^ 2) +
            α τ * (∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := by
        simp only [Fin.sum_univ_three]; ring
      rw [h1, hom_sq, mul_one]
      nlinarith [hα_rel]
    have hlow_V : (1 - inwardRadialSpeed4 g4 p) * V 0 ≤
        V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i) :=
      causal_lateral_pairing_ge_one_sub_inwardRadialSpeed4 g4 p
        (hvac.lorentzian.symm p hp_U) hh_pos_p hsq_pos_p.le hn_pos_p hsp_p_ne hV_causal hV0_pos
    -- Compare `inwardRadialSpeed4 g4 p` with `inwardRadialSpeed4 g4 q ≤ 1` along radial segment.
    let om_v : Vec3 := τ⁻¹ • spatialPart4 q
    have hom_v_norm : ‖om_v‖ = 1 := by
      dsimp [om_v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le), hlat]
      exact inv_mul_cancel₀ hτ_pos.ne'
    have hq_eq_om : q = mkSpacetimePt4 (-τ) (τ • om_v) := by
      dsimp [om_v]
      rw [smul_inv_smul₀ hτ_pos.ne']
      have h1 : -τ = q 0 := by dsimp [τ]; ring
      rw [h1, mkSpacetimePt4_eta]
    have hp_eq_om : p = mkSpacetimePt4 (-τ) ((τ + w τ) • om_v) := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ; dsimp only [p, Ψ, τ]; rw [spatialRescale4_zero, mkSpacetimePt4_zero]; ring
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
          ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
        dsimp only [p, Ψ, om_v]
        rw [spatialRescale4_spatialIdx4]
        dsimp only [spatialIdx4]
        rw [mkSpacetimePt4_succ]
        simp only [PiLp.smul_apply, smul_eq_mul, spatialPart4_apply]
        have hne : τ ≠ 0 := hτ_pos.ne'
        have h2 : α τ * τ = τ + w τ := by dsimp [α]; field_simp [hne]
        change α τ * q ⟨i.val + 1, _⟩ = (τ + w τ) * (τ⁻¹ * q ⟨i.val + 1, _⟩)
        rw [← h2, mul_assoc, mul_inv_cancel_left₀ hne]
    have hσ_q_le1 : inwardRadialSpeed4 g4 q ≤ 1 :=
      inwardRadialSpeed4_le_one_on_lateral dev W hq hlat
    have hw_Icc : w τ ∈ Icc (0 : ℝ) (c n) :=
      ⟨(hw_pos_deriv τ hτ_pos).1.le, (hw_dyadic n τ hn_Icc).1.le⟩
    have hlip := hc_lip n τ hn_Icc om_v hom_v_norm (w τ) hw_Icc
    rw [← hp_eq_om, ← hq_eq_om] at hlip
    have hσ_diff_le : inwardRadialSpeed4 g4 p - inwardRadialSpeed4 g4 q ≤ K n * w τ :=
      (abs_le.mp hlip).2
    have hKw_lt : K n * w τ < deriv w τ := (hw_dyadic n τ hn_Icc).2
    have hmargin_pos : 0 < deriv w τ + 1 - inwardRadialSpeed4 g4 p := by
      linarith [hσ_q_le1, hσ_diff_le, hKw_lt]
    have hprod_pos : 0 < α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := by
      calc 0 < (deriv w τ + 1 - inwardRadialSpeed4 g4 p) * V 0 :=
            mul_pos hmargin_pos hV0_pos
        _ = deriv w τ * V 0 + (1 - inwardRadialSpeed4 g4 p) * V 0 := by ring
        _ ≤ deriv w τ * V 0 + (V 0 + ∑ i : Fin 3, dirRadial4 p i * V (spatialIdx4 i)) := by
            linarith [hlow_V]
        _ = α τ * (V' 0 + ∑ i : Fin 3, dirRadial4 q i * V' (spatialIdx4 i)) := hout_id.symm
    exact (mul_pos_iff_of_pos_left (hα_pos τ hτ_pos)).mp hprod_pos
  let W' : StrictlyOutflowingWindow4 dev R (4 * Λ) Φ' :=
    { chart := chart'
      compatible_chart := hcompat'
      cone_subset_target := hcone_sub_target'
      eq_symm_on_target := heq_symm'
      δ_base := δ'_base
      δ_base_pos := hδ'_pos
      base_subset_target := hbase_sub_target'
      base_acausal := hbase_acausal'
      base_in_causal_future := hbase_future'
      t_future_increasing := ht_fut'
      spatial_posDef := hspatial_posDef'
      lapse_bounds := hlapse_bounds'
      spatial_metric_bounds := hspatial_bounds'
      shift_norm_le := hshift_le'
      lateral_outflow := fun q hq hlat V' hV' hfut =>
        le_of_lt (hstrict_outflow' q hq hlat V' hV' hfut)
      strict_lateral_outflow := hstrict_outflow' }
  -- Slice deformation bound `H'(t) ≤ H(t) + 1` on `t ∈ [-R, 0)`.
  have hH'_le : ∀ t ∈ Ico (-R) (0 : ℝ),
      windowDeformationMax4 dev Φ' t ≤ windowDeformationMax4 dev Φ t + 1 := by
    intro t ht
    have hτ_pos : 0 < -t := neg_pos.mpr ht.2
    unfold windowDeformationMax4
    have hB_ne : (Metric.closedBall (0 : Vec3) (-t)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hτ_pos.le⟩
    refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    let q := mkSpacetimePt4 t x
    have hq_cone : q ∈ shrinkingCone4 R :=
      ⟨by simpa [q] using ht.1, by simpa [q] using ht.2,
       by simpa [q, spatialPart4_mkSpacetimePt4] using hx_le⟩
    have hq_t : q ∈ chart'.target := hcone_sub_target' hq_cone
    obtain ⟨n, _, hΨq_th⟩ := hcone_dyadic q hq_cone
    obtain ⟨hh_pos_p, _, _, _, _, _, hdf_p⟩ := hc_bounds n (Ψ q) hΨq_th
    have hev_g' : g' =ᶠ[nhds q] pullbackSym2Field4 g4 Ψ := by
      filter_upwards [chart'.open_target.mem_nhds hq_t] with y hy
      exact hg'_eq_on_target y hy
    have hnorm_eq1 : observerDeformationNorm4 g' q =
        observerDeformationNorm4 (pullbackSym2Field4 g4 Ψ) q :=
      observerDeformationNorm4_congr_nhds hev_g'
    have hnorm_eq2 : observerDeformationNorm4 (pullbackSym2Field4 g4 Ψ) q =
        observerDeformationNorm4 g4 (Ψ q) :=
      observerDeformationNorm4_spatialRescale4_eq hU_open
        (fun a b => (hg4_cd a b).of_le (by simp)) hvac.lorentzian
        isOpen_Ioi (hα_cd.of_le (by simp))
        (show -q 0 ∈ Ioi (0 : ℝ) by simpa [q] using hτ_pos)
        (hα_pos (-q 0) (by simpa [q] using hτ_pos))
        hq_t.2.1 hh_pos_p
    have hΨq0 : (Ψ q) 0 = t := by
      dsimp only [Ψ, q]; rw [spatialRescale4_zero, mkSpacetimePt4_zero]
    dsimp only
    rw [show dev.pullbackMetric (Φ ∘ spatialRescale4 α) = g' from rfl,
        show mkSpacetimePt4 t x = q from rfl, hnorm_eq1, hnorm_eq2]
    rw [hΨq0] at hdf_p
    exact hdf_p
  refine ⟨α, W', hα_cd, hα_gt_one, fun τ hτ => (hα_Ioc_bounds τ hτ).2.1,
    fun ε hε hsmall => hasSmallLogDeformationAvg4_of_le_add_one dev hR hε W W'.toShrinkingVacuumEndWindow4 hH'_le hsmall,
    ?_⟩
  intro p hconv O hO
  obtain ⟨a, ha_pos, ha⟩ := hconv O hO
  refine ⟨a, ha_pos, fun q hq hqa => ?_⟩
  let Ψ_inv := spatialRescale4 (fun τ => (α τ)⁻¹)
  let q' := Ψ_inv q
  have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
  have hα_gt1 : 1 < α (-q 0) := hα_gt_one (-q 0) hτ_pos
  have hα_inv_pos : 0 < (α (-q 0))⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hα_gt1)
  have hα_inv_le1 : (α (-q 0))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_gt1.le
  have hq'0 : q' 0 = q 0 := by dsimp only [q', Ψ_inv]; exact spatialRescale4_zero _ q
  have hq'_cone : q' ∈ shrinkingCone4 R := by
    refine ⟨by rw [hq'0]; exact hq.1, by rw [hq'0]; exact hq.2.1, ?_⟩
    dsimp only [q', Ψ_inv]
    rw [spatialPart4_spatialRescale4, norm_smul, Real.norm_of_nonneg hα_inv_pos.le]
    calc (α (-q 0))⁻¹ * ‖spatialPart4 q‖
        ≤ 1 * (-q 0) := mul_le_mul hα_inv_le1 hq.2.2 (norm_nonneg _) zero_le_one
      _ = -q 0 := one_mul _
  have hΨq' : Ψ q' = q := by
    dsimp [Ψ, q', Ψ_inv]
    rw [spatialRescale4_comp]
    have hα_ne : α (-q 0) ≠ 0 := (lt_trans zero_lt_one hα_gt1).ne'
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [spatialRescale4_zero]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      rw [spatialRescale4_spatialIdx4, mul_inv_cancel₀ hα_ne, one_mul]
  have hΦq : Φ q = (Φ ∘ Ψ) q' := by dsimp [Function.comp]; rw [hΨq']
  rw [hΦq]
  exact ha q' hq'_cone (by rwa [hq'0])

/-- **Direct Reduction of `shrinking_vacuum_end_continuation` to `StrictlyOutflowingWindow4`**:
If uniform endpoint continuation holds at control scale `4 * Λ` for every
`StrictlyOutflowingWindow4`, then it holds at control scale `Λ ≥ 2` for every admissible
`ShrinkingVacuumEndWindow4` (including windows with null lateral boundaries and arbitrarily fast
vanishing exterior chart collars). -/
theorem shrinking_window_reduces_to_strictly_outflowing.{u}
    (Λ : ℝ) (hΛ : (2 : ℝ) ≤ Λ)
    (hstrict :
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ConnectedSpace M]
          (dev : VacuumDevelopment4 M),
          IsMaximalVacuumDevelopment4 dev →
          ∀ (R : ℝ) (_hR : 0 < R) (Φ' : SpacetimePt4 → M)
            (_W' : StrictlyOutflowingWindow4 dev R (4 * Λ) Φ'),
            HasSmallLogDeformationAvg4 dev R Φ' ε →
            ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
              ∀ q' ∈ shrinkingCone4 R, -a < q' 0 → Φ' q' ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M]
        (dev : VacuumDevelopment4 M),
        IsMaximalVacuumDevelopment4 dev →
        ∀ (R : ℝ) (_hR : 0 < R) (Φ : SpacetimePt4 → M)
          (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
          HasSmallLogDeformationAvg4 dev R Φ ε →
          ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
            ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O := by
  rcases hstrict with ⟨ε, hε_pos, hcore⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro M _ _ _ _ dev hmax R hR Φ W hsmall
  obtain ⟨α, W', _, _, _, hsmall_trans, hconv_trans⟩ :=
    exists_strictlyOutflowingWindow4 dev hR hΛ W
  obtain ⟨p, hp⟩ := hcore M dev hmax R hR (Φ ∘ spatialRescale4 α) W' (hsmall_trans ε hε_pos hsmall)
  exact ⟨p, hconv_trans p hp⟩

end TruthMines.VacuumShrinkingEndContinuation
end
