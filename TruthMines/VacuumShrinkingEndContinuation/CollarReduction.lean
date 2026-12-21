module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.MeanValue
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

end TruthMines.VacuumShrinkingEndContinuation
end
