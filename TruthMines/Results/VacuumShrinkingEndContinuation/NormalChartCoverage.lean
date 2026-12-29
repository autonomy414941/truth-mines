module

public import TruthMines.Results.VacuumShrinkingEndContinuation.NormalFrameExtension

/-!
# Global Normal Geodesic Chart Coverage, Lipschitz Stopping Graph, and Interior Tip (Stage IIb, §3)

Implements Sections 3A and 3B of **Proof II** (`Construct the regular frame`):

1. **Section 3A — Truncated Properness, Multiplicity-One Global Diffeomorphism, and Uniform
   `(2 √Λ)`-Lipschitz Stopping Time `L(y)`**:
   * On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`Λ ≥ 2`) with anchor `(C_boot, a, 𝒟_open, Z)`
     from `exists_normal_jacobi_anchor_and_bounds`, defines the interior geodesic stopping time
     `patchStopTime R 𝒟_open Z y`, the full interior synchronous domain
     `patchFullDomain R a 𝒟_open Z = {(s, y) | y ∈ ball 0 a, 0 < s < L(y)}`, and the truncated
     domains `patchTruncDomain R a r 𝒟_open Z` over `truncatedOpenCone4 a r`.
   * Proves `no_lateral_grazing_along_geodesic` from `W.strict_lateral_outflow`, openness of
     `patchFullDomain` and `patchTruncDomain`, properness of `patchPos4 Z` over every compact
     `K ⊆ truncatedOpenCone4 a r` via `hZ_cont_strip`, clopen image and clopen multiplicity-`≥ 2`
     locus `M₂ = ∅` on the connected truncated cones (anchored by multiplicity `1` near `(0, 0)`),
     and global bijectivity `Set.BijOn (patchPos4 Z) (patchFullDomain R a 𝒟_open Z) (fullOpenCone4 a)`.
   * Proves uniform `(2 * Real.sqrt Λ)`-Lipschitzness of `patchStopTime` across the entire closed
     ball `Metric.closedBall (0 : Vec3) a` by shooting past-directed timelike rays in `(s, y)`
     coordinates and using Gauss's Lemma `g = -ds² + h'(s, y)` (`h' ≤ 4 Λ I`) together with
     `W.strict_lateral_outflow`.
2. **Section 3B — Global `C^∞` Inverse `E⁻¹`, Unique Interior Tip `(s_*, y_*)`, and `C^∞` Strictly
   Spacelike Lateral Exit on `ball 0 a \ {y_*}`**:
   * Constructs the `C^∞` global inverse `E_inv : fullOpenCone4 a → ℝ × Vec3` with
     `‖fderiv ℝ E_inv q‖ ≤ 7 * Λ² * C_boot * (R / (-q 0))^(1/10000)`.
   * Proves slice shrinkage `O((-t)^(9999/10000))`, convergence to a unique interior tip
     `(s_*, y_*)` with `s_* = L(y_*) > 0` and `‖y_*‖ < a`, and
     `‖E_inv q - (s_*, y_*)‖ ≤ C_tip * (-q 0)^(9999/10000)` on all of `fullOpenCone4 a`.
   * Applies the Banach-space Implicit Function Theorem (`ContDiffAt.contDiffAt_implicitFunction`)
     and `W.strict_lateral_outflow` to establish `ContDiffOn ℝ ⊤ L (ball 0 a \ {y_*})` and the
     strict spacelike gradient margin `(fderiv ℝ L y w)² < wᵀ h'(L y, y) w` for all `w ≠ 0` on
     `ball 0 a \ {y_*}`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 3A.1. Open Target Cones, Causal Non-Vanishing of `V 0`, and Strict Lateral Grazing Exclusion -/

/-- Open truncated cone `Ω_r = {q | -a < q 0 < -r ∧ ‖spatialPart4 q‖ < -q 0}`. -/
def truncatedOpenCone4 (a r : ℝ) : Set SpacetimePt4 :=
  {q : SpacetimePt4 | -a < q 0 ∧ q 0 < -r ∧ ‖spatialPart4 q‖ < -q 0}

/-- Full open cone interior above `-a`: `Ω_0 = {q | -a < q 0 < 0 ∧ ‖spatialPart4 q‖ < -q 0}`. -/
def fullOpenCone4 (a : ℝ) : Set SpacetimePt4 :=
  {q : SpacetimePt4 | -a < q 0 ∧ q 0 < 0 ∧ ‖spatialPart4 q‖ < -q 0}

/-- Continuous linear extraction `q ↦ spatialPart4 q` on `SpacetimePt4`. -/
def spatialPartCLM4 : SpacetimePt4 →L[ℝ] Vec3 :=
  ∑ i : Fin 3, (coordCLM4 (spatialIdx4 i)).smulRight (basisVec3 i)

@[simp]
lemma spatialPartCLM4_apply (q : SpacetimePt4) :
    spatialPartCLM4 q = spatialPart4 q := by
  apply PiLp.ext
  intro j
  dsimp only [spatialPartCLM4]
  rw [_root_.sum_apply, piLp_sum_apply, Finset.sum_eq_single j]
  · simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, coordCLM4, spatialPart4_apply,
      spatialIdx4]
  · intro i _ hne
    simp [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma fin4_add_one_zero {h} : (⟨(0 : Fin 3).val + 1, h⟩ : Fin 4) = 1 := rfl
private lemma fin4_add_one_one {h} : (⟨(1 : Fin 3).val + 1, h⟩ : Fin 4) = 2 := rfl
private lemma fin4_add_one_two {h} : (⟨(2 : Fin 3).val + 1, h⟩ : Fin 4) = 3 := rfl

lemma isOpen_fullOpenCone4 (a : ℝ) : IsOpen (fullOpenCone4 a) := by
  have h1 : IsOpen {q : SpacetimePt4 | -a < q 0} :=
    isOpen_lt continuous_const (coordCLM4 0).continuous
  have h2 : IsOpen {q : SpacetimePt4 | q 0 < 0} :=
    isOpen_lt (coordCLM4 0).continuous continuous_const
  have h3 : IsOpen {q : SpacetimePt4 | ‖spatialPart4 q‖ < -q 0} :=
    isOpen_lt continuous_spatialPart4.norm (coordCLM4 0).continuous.neg
  exact h1.inter (h2.inter h3)

lemma truncatedOpenCone4_props {a r : ℝ} (hr_pos : 0 < r) (hra : r < a) :
    IsOpen (truncatedOpenCone4 a r) ∧
    Convex ℝ (truncatedOpenCone4 a r) ∧
    (truncatedOpenCone4 a r).Nonempty ∧
    IsConnected (truncatedOpenCone4 a r) ∧
    truncatedOpenCone4 a r ⊆ fullOpenCone4 a := by
  have hopen : IsOpen (truncatedOpenCone4 a r) := by
    have h1 : IsOpen {q : SpacetimePt4 | -a < q 0} :=
      isOpen_lt continuous_const (coordCLM4 0).continuous
    have h2 : IsOpen {q : SpacetimePt4 | q 0 < -r} :=
      isOpen_lt (coordCLM4 0).continuous continuous_const
    have h3 : IsOpen {q : SpacetimePt4 | ‖spatialPart4 q‖ < -q 0} :=
      isOpen_lt continuous_spatialPart4.norm (coordCLM4 0).continuous.neg
    exact h1.inter (h2.inter h3)
  have hconv : Convex ℝ (truncatedOpenCone4 a r) := by
    intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
    have h0_eq : (c₁ • q₁ + c₂ • q₂) 0 = c₁ * q₁ 0 + c₂ * q₂ 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have hsp_eq : spatialPart4 (c₁ • q₁ + c₂ • q₂) =
        c₁ • spatialPart4 q₁ + c₂ • spatialPart4 q₂ := by
      rw [← spatialPartCLM4_apply, map_add, map_smul, map_smul,
        spatialPartCLM4_apply, spatialPartCLM4_apply]
    by_cases hc₁0 : c₁ = 0
    · have hc₂1 : c₂ = 1 := by linarith
      subst hc₁0; subst hc₂1
      simpa only [zero_smul, one_smul, zero_add] using hq₂
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
      refine ⟨?_, ?_, ?_⟩
      · rw [h0_eq]
        have hlt1 : c₁ * (-a) < c₁ * q₁ 0 := mul_lt_mul_of_pos_left hq₁.1 hc₁_pos
        have hle2 : c₂ * (-a) ≤ c₂ * q₂ 0 := mul_le_mul_of_nonneg_left hq₂.1.le hc₂
        have hsum_a : c₁ * (-a) + c₂ * (-a) = -a := by linear_combination -a * hsum
        linarith only [hlt1, hle2, hsum_a]
      · rw [h0_eq]
        have hlt1 : c₁ * q₁ 0 < c₁ * (-r) := mul_lt_mul_of_pos_left hq₁.2.1 hc₁_pos
        have hle2 : c₂ * q₂ 0 ≤ c₂ * (-r) := mul_le_mul_of_nonneg_left hq₂.2.1.le hc₂
        have hsum_r : c₁ * (-r) + c₂ * (-r) = -r := by linear_combination -r * hsum
        linarith only [hlt1, hle2, hsum_r]
      · rw [hsp_eq, h0_eq]
        have htri : ‖c₁ • spatialPart4 q₁ + c₂ • spatialPart4 q₂‖ ≤
            c₁ * ‖spatialPart4 q₁‖ + c₂ * ‖spatialPart4 q₂‖ := by
          calc ‖c₁ • spatialPart4 q₁ + c₂ • spatialPart4 q₂‖
              ≤ ‖c₁ • spatialPart4 q₁‖ + ‖c₂ • spatialPart4 q₂‖ := norm_add_le _ _
            _ = c₁ * ‖spatialPart4 q₁‖ + c₂ * ‖spatialPart4 q₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
        have hlt1 : c₁ * ‖spatialPart4 q₁‖ < c₁ * (-q₁ 0) :=
          mul_lt_mul_of_pos_left hq₁.2.2 hc₁_pos
        have hle2 : c₂ * ‖spatialPart4 q₂‖ ≤ c₂ * (-q₂ 0) :=
          mul_le_mul_of_nonneg_left hq₂.2.2.le hc₂
        linarith only [htri, hlt1, hle2]
  have hne : (truncatedOpenCone4 a r).Nonempty := by
    refine ⟨mkSpacetimePt4 (- ((a + r) / 2)) 0, ?_, ?_, ?_⟩
    · rw [mkSpacetimePt4_zero]; linarith
    · rw [mkSpacetimePt4_zero]; linarith
    · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_zero]; linarith
  have hsub : truncatedOpenCone4 a r ⊆ fullOpenCone4 a := fun q hq =>
    ⟨hq.1, lt_trans hq.2.1 (by linarith), hq.2.2⟩
  exact ⟨hopen, hconv, hne, ⟨hne, hconv.isPreconnected⟩, hsub⟩

/-- At any point `q` where `(admSpatialBlock4 g4 q).PosDef` holds, every nonzero causal vector
`V : Fin 4 → ℝ` (`V ≠ 0`, `Vᵀ (g4 q) V ≤ 0`) has `V 0 ≠ 0`. -/
lemma causal_vec_zero_ne_zero_of_spatial_posDef {g4 : Sym2Field4} {q : SpacetimePt4}
    (hh : (admSpatialBlock4 g4 q).PosDef) {V : Fin 4 → ℝ}
    (hV_ne : V ≠ 0) (hV_causal : dotProduct V ((g4 q).mulVec V) ≤ 0) :
    V 0 ≠ 0 := by
  intro hV0
  let v3 : Fin 3 → ℝ := fun i => V (spatialIdx4 i)
  have hv3_ne : v3 ≠ 0 := by
    intro hv3
    apply hV_ne
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; exact hV0
    · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
      let i : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
      rw [hμi]
      exact congrFun hv3 i
  have hquad : dotProduct V ((g4 q).mulVec V) =
      dotProduct v3 ((admSpatialBlock4 g4 q).mulVec v3) := by
    dsimp only [admSpatialBlock4, v3, spatialIdx4]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, hV0, zero_mul, mul_zero,
      fin4_add_one_zero, fin4_add_one_one, fin4_add_one_two]
    ring
  have hpos := hh.dotProduct_mulVec_pos hv3_ne
  rw [star_trivial] at hpos
  linarith only [hV_causal, hquad, hpos]

/-- Along any `C¹` curve `γ : ℝ → SpacetimePt4` with `HasDerivAt (fun τ => (γ τ) μ) (V μ) τ₀`
for all `μ : Fin 4` and `spatialPart4 (γ τ₀) ≠ 0`, `τ ↦ (γ τ) 0 + ‖spatialPart4 (γ τ)‖` has
derivative `V 0 + ∑ i : Fin 3, (spatialPart4 (γ τ₀) i / ‖spatialPart4 (γ τ₀)‖) * V (spatialIdx4 i)`
at `τ₀`. -/
lemma hasDerivAt_lateral_func4 {γ : ℝ → SpacetimePt4} {V : Fin 4 → ℝ} {τ₀ : ℝ}
    (hd : ∀ μ : Fin 4, HasDerivAt (fun τ => (γ τ) μ) (V μ) τ₀)
    (hsp_ne : spatialPart4 (γ τ₀) ≠ 0) :
    HasDerivAt (fun τ => (γ τ) 0 + ‖spatialPart4 (γ τ)‖)
      (V 0 + ∑ i : Fin 3, (spatialPart4 (γ τ₀) i / ‖spatialPart4 (γ τ₀)‖) * V (spatialIdx4 i))
      τ₀ := by
  let x₀ := spatialPart4 (γ τ₀)
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hsp_ne
  have hnorm_eq : ∀ τ : ℝ, ‖spatialPart4 (γ τ)‖ =
      Real.sqrt (∑ i : Fin 3, ((γ τ) (spatialIdx4 i)) ^ 2) := by
    intro τ
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  have hsum_pos : 0 < ∑ i : Fin 3, ((γ τ₀) (spatialIdx4 i)) ^ 2 := by
    have h1 : Real.sqrt (∑ i : Fin 3, ((γ τ₀) (spatialIdx4 i)) ^ 2) = ‖x₀‖ := (hnorm_eq τ₀).symm
    have hsq := pow_pos hnorm_pos 2
    rw [← h1, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact hsq
  have hsum_d : HasDerivAt (fun τ => ∑ i : Fin 3, ((γ τ) (spatialIdx4 i)) ^ 2)
      (∑ i : Fin 3, 2 * x₀ i * V (spatialIdx4 i)) τ₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi : (γ τ₀) (spatialIdx4 i) = x₀ i := rfl
    exact ((hd (spatialIdx4 i)).pow 2).congr_deriv (by rw [hi]; ring)
  have hsqrt_d : HasDerivAt (fun τ => ‖spatialPart4 (γ τ)‖)
      (∑ i : Fin 3, (x₀ i / ‖x₀‖) * V (spatialIdx4 i)) τ₀ := by
    have h1 := hsum_d.sqrt hsum_pos.ne'
    have hfn : (fun τ => Real.sqrt (∑ i : Fin 3, ((γ τ) (spatialIdx4 i)) ^ 2)) =
        (fun τ => ‖spatialPart4 (γ τ)‖) := by
      funext τ; exact (hnorm_eq τ).symm
    rw [hfn, ← hnorm_eq τ₀] at h1
    refine h1.congr_deriv ?_
    rw [hnorm_eq τ₀] at hnorm_pos ⊢
    let s₀ := Real.sqrt (∑ i : Fin 3, ((γ τ₀) (spatialIdx4 i)) ^ 2)
    have hs₀_ne : s₀ ≠ 0 := hnorm_pos.ne'
    change (∑ i : Fin 3, 2 * x₀ i * V (spatialIdx4 i)) / (2 * s₀) =
      ∑ i : Fin 3, (x₀ i / s₀) * V (spatialIdx4 i)
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hs₀_ne]
  exact (hd 0).add hsqrt_d

/-- **Strict Outward Derivative at the Lateral Boundary**:
On a `StrictlyOutflowingWindow4 dev R Λ Φ`, at any `q ∈ shrinkingCone4 R` on the lateral cone
`‖spatialPart4 q‖ = -q 0`, every future-directed causal vector `V` (`Vᵀ g4 V ≤ 0` and `0 < V 0`)
satisfies `spatialPart4 q ≠ 0` and
`0 < V 0 + ∑ i : Fin 3, (spatialPart4 q i / ‖spatialPart4 q‖) * V (spatialIdx4 i)`. -/
lemma strict_lateral_outflow_of_zero_pos {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    {q : SpacetimePt4} (hq_cone : q ∈ shrinkingCone4 R)
    (hlat : ‖spatialPart4 q‖ = -q 0)
    {V : Fin 4 → ℝ}
    (hV_causal : dotProduct V (((dev.pullbackMetric Φ) q).mulVec V) ≤ 0)
    (hV0_pos : 0 < V 0) :
    spatialPart4 q ≠ 0 ∧
    0 < V 0 + ∑ i : Fin 3, (spatialPart4 q i / ‖spatialPart4 q‖) * V (spatialIdx4 i) := by
  have hsp_ne : spatialPart4 q ≠ 0 := by
    intro h0
    have hnorm0 : ‖spatialPart4 q‖ = 0 := by rw [h0, norm_zero]
    linarith [hq_cone.2.1, hlat, hnorm0]
  have hV_fut : dev.pullbackTimePairing Φ q V < 0 :=
    (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
      W.chart.open_target Subset.rfl W.eq_symm_on_target (W.cone_subset_target hq_cone)
      (W.spatial_posDef q hq_cone) (W.t_future_increasing q hq_cone) hV_causal).mpr hV0_pos
  exact ⟨hsp_ne, W.strict_lateral_outflow q hq_cone hlat V hV_causal hV_fut⟩

/-- On any ray `y ∈ Y_adm` along which `[0, s₁] × {y} ⊆ 𝒟_open`, `(patchFrame4 Z (τ, y) 0) 0 > 0`
and `τ ↦ (patchPos4 Z (τ, y)) 0` has positive derivative and satisfies
`-a ≤ (patchPos4 Z (τ, y)) 0` on `[0, s₁]`. -/
lemma patch_time_strictMono_on_open {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ a : ℝ}
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {𝒟_open : Set (ℝ × Vec3)} {Z : ℝ × Vec3 → State20}
    (h𝒟_open : IsOpen 𝒟_open)
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open)
    (hZ_zero : ∀ y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W},
      ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 (dev.pullbackMetric Φ) a y)
    (hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W)
    (hZ_ode : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 (dev.pullbackMetric Φ) (Z p)) p.1)
    (hZ_orth : ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        (((dev.pullbackMetric Φ) (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c)
    {y : Vec3} (hy_adm : y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W})
    {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hseg : ∀ τ ∈ Icc 0 s₁, (τ, y) ∈ 𝒟_open) :
    (∀ τ ∈ Icc 0 s₁, 0 < patchFrame4 Z (τ, y) 0 0) ∧
    (∀ τ ∈ Icc 0 s₁, ∀ μ : Fin 4,
      HasDerivAt (fun r => (patchPos4 Z (r, y)) μ) (patchFrame4 Z (τ, y) 0 μ) τ) ∧
    (∀ τ ∈ Icc 0 s₁, -a ≤ (patchPos4 Z (τ, y)) 0) ∧
    (∀ τ ∈ Ioc 0 s₁, -a < (patchPos4 Z (τ, y)) 0) := by
  let g4 := dev.pullbackMetric Φ
  obtain ⟨_, _, _, _, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  obtain ⟨_, hfr_cd, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W a h𝒟_open hZ_cd hZ_zero hZ_adm
  obtain ⟨hp0_y, hfr0_y, _, _, _⟩ := hinit0 y hy_adm
  have hcomp_d : ∀ τ ∈ Icc 0 s₁, ∀ μ : Fin 4,
      HasDerivAt (fun r => (patchPos4 Z (r, y)) μ) (patchFrame4 Z (τ, y) 0 μ) τ := by
    intro τ hτ μ
    have hd_z := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt τ
      (hZ_ode (τ, y) (hseg τ hτ))
    have hval : ((coordCLM4 μ).comp state20Pos) (geodesicFrameSpray20 g4 (Z (τ, y))) =
        patchFrame4 Z (τ, y) 0 μ := by
      change (state20Pos (geodesicFrameSpray20 g4 (Z (τ, y)))) μ = patchFrame4 Z (τ, y) 0 μ
      dsimp [geodesicFrameSpray20, patchFrame4]
      rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
      · simp [PiLp.smul_apply]
      · intro ν _ hne; simp [PiLp.smul_apply, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    rwa [hval] at hd_z
  have hU0_ne : ∀ τ ∈ Icc 0 s₁, patchFrame4 Z (τ, y) 0 0 ≠ 0 := by
    intro τ hτ
    have hp := hseg τ hτ
    have hq_adm : patchPos4 Z (τ, y) ∈ windowAdmOpen4 W := hZ_adm (τ, y) hp
    have hh : (admSpatialBlock4 g4 (patchPos4 Z (τ, y))).PosDef := hq_adm.2
    have hUU : dotProduct (patchFrame4 Z (τ, y) 0)
        ((g4 (patchPos4 Z (τ, y))).mulVec (patchFrame4 Z (τ, y) 0)) = -1 := by
      have h0 := hZ_orth (τ, y) hp 0 0
      dsimp only [patchFrame4, patchPos4]
      simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
    have hU_ne : patchFrame4 Z (τ, y) 0 ≠ 0 := by
      intro h0; rw [h0] at hUU; simp [dotProduct] at hUU
    exact causal_vec_zero_ne_zero_of_spatial_posDef hh hU_ne (by linarith only [hUU])
  have hU0_zero_pos : 0 < patchFrame4 Z (0, y) 0 0 := by
    rw [hfr0_y 0, initLorentzFrame4_zero]
    dsimp only [admObserverVec4]
    have hn_pos := (hpt_adm (mkSpacetimePt4 (-a) y) hy_adm).1
    simp [hn_pos]
  have hU0_cont : ContinuousOn (fun τ => patchFrame4 Z (τ, y) 0 0) (Icc 0 s₁) := by
    refine ((hfr_cd 0 0).continuousOn).comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro τ hτ; exact hseg τ hτ
  have hU0_pos : ∀ τ ∈ Icc 0 s₁, 0 < patchFrame4 Z (τ, y) 0 0 := by
    intro τ hτ
    by_contra hnot
    have hle : patchFrame4 Z (τ, y) 0 0 ≤ 0 := le_of_not_gt hnot
    have h0_mem : (0 : ℝ) ∈ Icc (patchFrame4 Z (τ, y) 0 0) (patchFrame4 Z (0, y) 0 0) :=
      ⟨hle, hU0_zero_pos.le⟩
    have hsub : Icc 0 τ ⊆ Icc 0 s₁ := Icc_subset_Icc_right hτ.2
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc' hτ.1 (hU0_cont.mono hsub) h0_mem
    exact hU0_ne c (hsub hc_mem) hc_eq
  have hstrict : StrictMonoOn (fun τ => (patchPos4 Z (τ, y)) 0) (Icc 0 s₁) := by
    have hcont : ContinuousOn (fun τ => (patchPos4 Z (τ, y)) 0) (Icc 0 s₁) :=
      fun τ hτ => ((hcomp_d τ hτ 0).hasDerivWithinAt).continuousWithinAt
    exact strictMonoOn_of_deriv_pos (convex_Icc 0 s₁) hcont fun τ hτ => by
      rw [(hcomp_d τ (interior_subset hτ) 0).deriv]
      exact hU0_pos τ (interior_subset hτ)
  have hge_a : ∀ τ ∈ Icc 0 s₁, -a ≤ (patchPos4 Z (τ, y)) 0 := by
    intro τ hτ
    have h0_val : (patchPos4 Z (0, y)) 0 = -a := by rw [hp0_y, mkSpacetimePt4_zero]
    rw [← h0_val]
    exact hstrict.monotoneOn ⟨le_rfl, hs₁⟩ hτ hτ.1
  have hgt_a : ∀ τ ∈ Ioc 0 s₁, -a < (patchPos4 Z (τ, y)) 0 := by
    intro τ hτ
    have h0_val : (patchPos4 Z (0, y)) 0 = -a := by rw [hp0_y, mkSpacetimePt4_zero]
    rw [← h0_val]
    exact hstrict ⟨le_rfl, hs₁⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  exact ⟨hU0_pos, hcomp_d, hge_a, hgt_a⟩

/-- **No Lateral Grazing Before Endpoint**:
Along any geodesic segment `τ ∈ [0, s₁]` (`s₁ > 0`, `y ∈ closedBall 0 a`) remaining in
`𝒟_open` and `shrinkingCone4 R` on a `StrictlyOutflowingWindow4`:
1. `‖spatialPart4 (patchPos4 Z (τ₀, y))‖ < -(patchPos4 Z (τ₀, y)) 0` for every `τ₀ ∈ [0, s₁)`;
2. `y ∈ Metric.ball (0 : Vec3) a` (`‖y‖ < a`);
3. `patchPos4 Z (τ, y) ∈ fullOpenCone4 a` for every `τ ∈ (0, s₁)`. -/
lemma no_lateral_grazing_along_geodesic {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ a : ℝ} (_ha_pos : 0 < a)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    {𝒟_open : Set (ℝ × Vec3)} {Z : ℝ × Vec3 → State20}
    (h𝒟_open : IsOpen 𝒟_open)
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open)
    (hZ_zero : ∀ y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4},
      ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 (dev.pullbackMetric Φ) a y)
    (hball_Y : ∀ y ∈ Metric.closedBall (0 : Vec3) a,
      y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4})
    (hZ_adm : ∀ p ∈ 𝒟_open, state20Pos (Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4)
    (hZ_ode : ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 (dev.pullbackMetric Φ) (Z p)) p.1)
    (hZ_orth : ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        (((dev.pullbackMetric Φ) (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c)
    {y : Vec3} (hy_cb : y ∈ Metric.closedBall (0 : Vec3) a)
    {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hray : ∀ τ ∈ Icc 0 s₁, (τ, y) ∈ 𝒟_open ∧ patchPos4 Z (τ, y) ∈ shrinkingCone4 R) :
    (∀ τ₀ ∈ Ico 0 s₁, ‖spatialPart4 (patchPos4 Z (τ₀, y))‖ < -(patchPos4 Z (τ₀, y)) 0) ∧
    y ∈ Metric.ball (0 : Vec3) a ∧
    (∀ τ ∈ Ioo 0 s₁, patchPos4 Z (τ, y) ∈ fullOpenCone4 a) := by
  let g4 := dev.pullbackMetric Φ
  have hy_adm := hball_Y y hy_cb
  obtain ⟨hU0_pos, hcomp_d, _, hgt_a⟩ :=
    patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 h𝒟_open hZ_cd hZ_zero
      hZ_adm hZ_ode hZ_orth hy_adm hs₁.le (fun τ hτ => (hray τ hτ).1)
  have hno_touch : ∀ τ₀ ∈ Ico 0 s₁,
      ‖spatialPart4 (patchPos4 Z (τ₀, y))‖ < -(patchPos4 Z (τ₀, y)) 0 := by
    intro τ₀ hτ₀
    have hc₀ : τ₀ ∈ Icc 0 s₁ := ⟨hτ₀.1, hτ₀.2.le⟩
    have hq₀_cone := (hray τ₀ hc₀).2
    refine lt_of_le_of_ne hq₀_cone.2.2 ?_
    intro hlat
    have hU_causal : dotProduct (patchFrame4 Z (τ₀, y) 0)
        ((g4 (patchPos4 Z (τ₀, y))).mulVec (patchFrame4 Z (τ₀, y) 0)) ≤ 0 := by
      have h0 := hZ_orth (τ₀, y) (hray τ₀ hc₀).1 0 0
      have h1 : dotProduct (patchFrame4 Z (τ₀, y) 0)
          ((g4 (patchPos4 Z (τ₀, y))).mulVec (patchFrame4 Z (τ₀, y) 0)) = -1 := by
        dsimp only [patchFrame4, patchPos4]
        simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
      linarith only [h1]
    obtain ⟨hsp_ne, hd_pos⟩ :=
      strict_lateral_outflow_of_zero_pos dev W hq₀_cone hlat hU_causal (hU0_pos τ₀ hc₀)
    let f_lat : ℝ → ℝ := fun τ =>
      (patchPos4 Z (τ, y)) 0 + ‖spatialPart4 (patchPos4 Z (τ, y))‖
    have hf_d : HasDerivAt f_lat
        (patchFrame4 Z (τ₀, y) 0 0 +
          ∑ i : Fin 3,
            (spatialPart4 (patchPos4 Z (τ₀, y)) i / ‖spatialPart4 (patchPos4 Z (τ₀, y))‖) *
              patchFrame4 Z (τ₀, y) 0 (spatialIdx4 i)) τ₀ :=
      hasDerivAt_lateral_func4 (fun μ => hcomp_d τ₀ hc₀ μ) hsp_ne
    have hf₀ : f_lat τ₀ = 0 := by dsimp only [f_lat]; linarith only [hlat]
    have htend := (hasDerivAt_iff_tendsto_slope.mp hf_d).mono_left
      (nhdsWithin_mono τ₀ (fun τ (h : τ ∈ Ioi τ₀) => ne_of_gt h))
    have hev_nonpos : ∀ᶠ τ in 𝓝[>] τ₀, slope f_lat τ₀ τ ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hτ₀.2] with τ hτ
      have hc : τ ∈ Icc 0 s₁ := ⟨le_trans hτ₀.1 hτ.1.le, hτ.2.le⟩
      have hfτ_le : f_lat τ ≤ 0 := by
        dsimp only [f_lat]; linarith only [(hray τ hc).2.2.2]
      rw [slope_def_field, hf₀, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hfτ_le (sub_pos.mpr hτ.1).le
    have hd_le : patchFrame4 Z (τ₀, y) 0 0 +
        ∑ i : Fin 3,
          (spatialPart4 (patchPos4 Z (τ₀, y)) i / ‖spatialPart4 (patchPos4 Z (τ₀, y))‖) *
            patchFrame4 Z (τ₀, y) 0 (spatialIdx4 i) ≤ 0 :=
      le_of_tendsto htend hev_nonpos
    linarith only [hd_pos, hd_le]
  have hy_ball : y ∈ Metric.ball (0 : Vec3) a := by
    have h0 := hno_touch 0 ⟨le_rfl, hs₁⟩
    have hp0 : patchPos4 Z (0, y) = mkSpacetimePt4 (-a) y := by
      dsimp only [patchPos4]; rw [(hZ_zero y hy_adm).2]
      dsimp only [initState20]; exact state20Pos_mkState20 _ _
    rw [hp0, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, neg_neg] at h0
    simpa [Metric.mem_ball] using h0
  have hfull : ∀ τ ∈ Ioo 0 s₁, patchPos4 Z (τ, y) ∈ fullOpenCone4 a := fun τ hτ =>
    ⟨hgt_a τ ⟨hτ.1, hτ.2.le⟩,
     (hray τ ⟨hτ.1.le, hτ.2.le⟩).2.2.1,
     hno_touch τ ⟨hτ.1.le, hτ.2⟩⟩
  exact ⟨hno_touch, hy_ball, hfull⟩

/-! ### 3A.2. Stopping Time `patchStopTime`, Open Synchronous Domains, Properness, and Global Bijectivity -/

/-- Set of admissible proper times `s ≥ 0` on ray `y` keeping `[0, s] × {y}` inside `𝒟_open` and
`shrinkingCone4 R`. -/
def patchRayAdmSet (R : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20) (y : Vec3) :
    Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ τ ∈ Icc 0 s, (τ, y) ∈ 𝒟_open ∧ patchPos4 Z (τ, y) ∈ shrinkingCone4 R}

/-- Normal geodesic stopping time `L(y) = sup (patchRayAdmSet R 𝒟_open Z y)`. -/
def patchStopTime (R : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20) (y : Vec3) : ℝ :=
  sSup (patchRayAdmSet R 𝒟_open Z y)

/-- Full interior synchronous coordinate domain
`𝒟_full = {(s, y) | 0 < s ∧ y ∈ ball 0 a ∧ s < L(y)}`. -/
def patchFullDomain (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20) :
    Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | 0 < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) a ∧
    p.1 < patchStopTime R 𝒟_open Z p.2}

/-- Truncated interior synchronous coordinate domain
`𝒟_trunc(r) = {p ∈ 𝒟_full | (patchPos4 Z p) 0 < -r}`. -/
def patchTruncDomain (R a r : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20) :
    Set (ℝ × Vec3) :=
  {p ∈ patchFullDomain R a 𝒟_open Z | (patchPos4 Z p) 0 < -r}

/-- Reusable bundle packaging the Stage-IIb anchor slice `a ∈ (0, min R 1]`, canonical `C^∞`
geodesic + parallel-frame patch `(𝒟_open, Z)`, and uniform Jacobi / `(DE)⁻¹` / `|∇U|_{G_U}` bounds
produced by `exists_normal_jacobi_anchor_and_bounds`. -/
structure NormalGeodesicAnchorData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) where
  C_boot : ℝ
  a : ℝ
  𝒟_open : Set (ℝ × Vec3)
  Z : ℝ × Vec3 → State20
  hC_boot : 1 ≤ C_boot
  ha_pos : 0 < a
  ha_le_R : a ≤ R
  ha_le_1 : a ≤ 1
  hexp_amp :
    ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp ((max (200 * Λ) (256 * Λ ^ 3)) * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_boot * (R / (-t₂)) ^ ((1 : ℝ) / 10000)
  hu012 :
    ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvMax4 (dev.pullbackMetric Φ) 0 t +
        sliceCurvMax4 (dev.pullbackMetric Φ) 1 t +
        sliceCurvMax4 (dev.pullbackMetric Φ) 2 t ≤
        C_boot * (-t) ^ (-(16 : ℝ) / 100)
  h𝒟_open : IsOpen 𝒟_open
  hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z 𝒟_open
  hZ_zero :
    ∀ y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W},
      ((0 : ℝ), y) ∈ 𝒟_open ∧ Z (0, y) = initState20 (dev.pullbackMetric Φ) a y
  hball_Y :
    ∀ y ∈ Metric.closedBall (0 : Vec3) a,
      y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W}
  hZ_star :
    ∀ p ∈ 𝒟_open,
      p.2 ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W} ∧
      state20Pos (Z p) ∈ windowAdmOpen4 W ∧
      ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → (θ * p.1, p.2) ∈ 𝒟_open
  hZ_ode :
    ∀ p ∈ 𝒟_open,
      HasDerivAt (fun τ => Z (τ, p.2)) (geodesicFrameSpray20 (dev.pullbackMetric Φ) (Z p)) p.1
  hZ_orth :
    ∀ p ∈ 𝒟_open, ∀ b c : Fin 4,
      dotProduct (state20Frame (Z p) b)
        (((dev.pullbackMetric Φ) (state20Pos (Z p))).mulVec (state20Frame (Z p) c)) =
        minkowskiMetric4 (state20Pos (Z p)) b c
  hZ_capture :
    ∀ {y : Vec3}, y ∈ {y : Vec3 | mkSpacetimePt4 (-a) y ∈ windowAdmOpen4 W} →
      ∀ {s₁ : ℝ}, 0 ≤ s₁ → ∀ {z : ℝ → State20},
        z 0 = initState20 (dev.pullbackMetric Φ) a y →
        (∀ s ∈ Icc 0 s₁, state20Pos (z s) ∈ windowAdmOpen4 W) →
        (∀ s ∈ Icc 0 s₁, HasDerivWithinAt z
          (geodesicFrameSpray20 (dev.pullbackMetric Φ) (z s)) (Icc 0 s₁) s) →
        ∀ s ∈ Icc 0 s₁, (s, y) ∈ 𝒟_open ∧ Z (s, y) = z s
  hZ_cont_strip :
    ∀ {y : Vec3}, y ∈ Metric.closedBall (0 : Vec3) a →
      ∀ {r s₁ : ℝ}, 0 < r → r ≤ a → 0 < s₁ →
        (∀ s ∈ Ico 0 s₁,
          (s, y) ∈ 𝒟_open ∧
          state20Pos (Z (s, y)) ∈ shrinkingCone4 R ∧
          (state20Pos (Z (s, y))) 0 ≤ -r) →
        (s₁, y) ∈ 𝒟_open ∧
        state20Pos (Z (s₁, y)) ∈ shrinkingCone4 R ∧
        (state20Pos (Z (s₁, y))) 0 ≤ -r
  hray_bounds :
    ∀ {y : Vec3}, y ∈ Metric.closedBall (0 : Vec3) a →
      ∀ {s₁ : ℝ}, 0 ≤ s₁ →
        (∀ τ ∈ Icc 0 s₁, (τ, y) ∈ 𝒟_open ∧ patchPos4 Z (τ, y) ∈ shrinkingCone4 R) →
        let g4 := dev.pullbackMetric Φ
        let q := patchPos4 Z (s₁, y)
        let U := patchFrame4 Z (s₁, y) 0
        let b_U := - dotProduct U ((g4 q).mulVec (admObserverVec4 g4 q))
        s₁ < Λ * a ∧
        -a ≤ q 0 ∧ q 0 < 0 ∧
        1 ≤ b_U ∧
        b_U ≤ C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) ∧
        (∀ w : Fin 3 → ℝ,
          (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
            dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ∧
          dotProduct w ((patchSyncMetric3 g4 Z (s₁, y)).mulVec w) ≤
            4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) ∧
        (patchSyncMetric3 g4 Z (s₁, y)).PosDef ∧
        IsUnit (patchJacobiJ3 g4 Z (s₁, y)).det ∧
        frobNormSq3 (patchJacobiJ3 g4 Z (s₁, y)) ≤ 81 * Λ ^ 2 ∧
        frobNormSq3 ((patchJacobiJ3 g4 Z (s₁, y))⁻¹) ≤ 12 * Λ ∧
        frobNormSq3 (patchJacobiK3 g4 Z (s₁, y)) ≤ ((32 * Λ ^ 2 * a)⁻¹) ^ 2 ∧
        (∃ DE_equiv : (ℝ × Vec3) ≃L[ℝ] SpacetimePt4,
          HasStrictFDerivAt (patchPos4 Z) (DE_equiv : (ℝ × Vec3) →L[ℝ] SpacetimePt4) (s₁, y) ∧
          (∀ X : SpacetimePt4,
            (DE_equiv.symm X).1 = - dotProduct (fun μ => X μ) ((g4 q).mulVec U) ∧
            ‖DE_equiv.symm X‖ ≤ 7 * Λ ^ 2 * b_U * ‖X‖)) ∧
        (∀ {U_loc : SpacetimePt4 → Fin 4 → ℝ},
          (∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U_loc r μ) q) →
          ((fun p => U_loc (patchPos4 Z p)) =ᶠ[nhds (s₁, y)] (fun p => patchFrame4 Z p 0)) →
          unitObserverDeformationNorm4 g4 U_loc q ≤ (8 * Λ * a)⁻¹)

/-- Direct constructor wrapping `exists_normal_jacobi_anchor_and_bounds` into
`NormalGeodesicAnchorData4`. -/
theorem exists_normalGeodesicAnchorData4 {Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) :
    ∃ ε_jacobi : ℝ, 0 < ε_jacobi ∧ ε_jacobi ≤ (1 : ℝ) / 10000 ∧
      ∀ {M : Type*} [TopologicalSpace M]
        (dev : VacuumDevelopment4 M) {R : ℝ} (_hR : 0 < R)
        {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
        HasSmallLogDeformationAvg4 dev R Φ ε_jacobi →
        Nonempty (NormalGeodesicAnchorData4 dev R Λ Φ W) := by
  obtain ⟨ε_jacobi, hε_pos, hε_le, _, hmain⟩ := exists_normal_jacobi_anchor_and_bounds hΛ
  refine ⟨ε_jacobi, hε_pos, hε_le, ?_⟩
  intro M _ dev R hR Φ W hsmall
  obtain ⟨C_boot, a, 𝒟_open, Z, hC_boot, ha_pos, ha_le_R, ha_le_1, _,
    hexp_amp, _, hu012, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip, hray_bounds⟩ :=
    hmain dev hR W hsmall
  exact ⟨⟨C_boot, a, 𝒟_open, Z, hC_boot, ha_pos, ha_le_R, ha_le_1,
    hexp_amp, hu012, h𝒟_open, hZ_cd, hZ_zero, hball_Y, hZ_star, hZ_ode,
    hZ_orth, hZ_capture, hZ_cont_strip, hray_bounds⟩⟩

/-- **Fundamental Properties of `patchStopTime`, Openness of `patchFullDomain` and
`patchTruncDomain`, and the Lateral-Exit vs. Tip Ray Dichotomy**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`Λ ≥ 2`) with anchor `A`:
1. for all `y ∈ closedBall 0 A.a`, `0 ∈ patchRayAdmSet`, `patchRayAdmSet` is downward-closed and
   bounded above by `Λ * A.a`, and `0 ≤ L y ≤ Λ * A.a`;
2. on the rim `‖y‖ = A.a`, `L y = 0`; on the interior `y ∈ ball 0 A.a`, `0 < L y`, every
   `s ∈ [0, L y)` belongs to `patchRayAdmSet`, and every `s ∈ (0, L y)` maps into `fullOpenCone4 A.a`;
3. `(s, y) ∈ patchFullDomain ↔ 0 < s ∧ y ∈ closedBall 0 A.a ∧ s ∈ patchRayAdmSet y ∧ E(s, y) ∈ fullOpenCone4 A.a`;
4. `patchFullDomain` and `patchTruncDomain` are open subsets of `A.𝒟_open`;
5. every `y ∈ ball 0 A.a` either exits through the lateral boundary before `t = 0`
   (`(L y, y) ∈ A.𝒟_open`, `E(L y, y) ∈ shrinkingCone4 R`, `‖spatialPart4 (E(L y, y))‖ = -(E(L y, y)) 0`)
   or converges to the cone tip `0 : SpacetimePt4` (`Tendsto (fun s => E(s, y)) (𝓝[<] (L y)) (nhds 0)`). -/
theorem patchStopTime_props_and_open_domain {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    let L := patchStopTime R A.𝒟_open A.Z
    let 𝒟_full := patchFullDomain R A.a A.𝒟_open A.Z
    (∀ y ∈ Metric.closedBall (0 : Vec3) A.a,
      (0 : ℝ) ∈ patchRayAdmSet R A.𝒟_open A.Z y ∧
      (∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ∈ patchRayAdmSet R A.𝒟_open A.Z y →
        s₁ ∈ patchRayAdmSet R A.𝒟_open A.Z y) ∧
      BddAbove (patchRayAdmSet R A.𝒟_open A.Z y) ∧
      0 ≤ L y ∧ L y ≤ Λ * A.a) ∧
    (∀ y : Vec3, ‖y‖ = A.a → L y = 0) ∧
    (∀ y ∈ Metric.ball (0 : Vec3) A.a,
      0 < L y ∧
      (∀ s ∈ Ico 0 (L y), s ∈ patchRayAdmSet R A.𝒟_open A.Z y) ∧
      (∀ s ∈ Ioo 0 (L y), patchPos4 A.Z (s, y) ∈ fullOpenCone4 A.a)) ∧
    (∀ p : ℝ × Vec3,
      p ∈ 𝒟_full ↔
        0 < p.1 ∧ p.2 ∈ Metric.closedBall (0 : Vec3) A.a ∧
        p.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p.2 ∧
        patchPos4 A.Z p ∈ fullOpenCone4 A.a) ∧
    (𝒟_full ⊆ A.𝒟_open ∧ IsOpen 𝒟_full ∧
      ∀ r : ℝ, IsOpen (patchTruncDomain R A.a r A.𝒟_open A.Z) ∧
        (∀ p ∈ patchTruncDomain R A.a r A.𝒟_open A.Z,
          patchPos4 A.Z p ∈ truncatedOpenCone4 A.a r)) ∧
    (∀ y ∈ Metric.ball (0 : Vec3) A.a,
      ((L y, y) ∈ A.𝒟_open ∧
        patchPos4 A.Z (L y, y) ∈ shrinkingCone4 R ∧
        ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ = -(patchPos4 A.Z (L y, y)) 0) ∨
      Filter.Tendsto (fun s => patchPos4 A.Z (s, y)) (𝓝[<] (L y)) (nhds 0)) := by
  intro L 𝒟_full
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  let O_seg : Set (ℝ × Vec3) :=
    {p ∈ A.𝒟_open |
      (patchPos4 A.Z p) 0 < 0 ∧
      ‖spatialPart4 (patchPos4 A.Z p)‖ < -(patchPos4 A.Z p) 0}
  have hO_seg_open : IsOpen O_seg := by
    have hc0 : ContinuousOn (fun p => (patchPos4 A.Z p) 0) A.𝒟_open :=
      (coordCLM4 0).continuous.comp_continuousOn hpos_cd.continuousOn
    have hcsp : ContinuousOn (fun p => ‖spatialPart4 (patchPos4 A.Z p)‖) A.𝒟_open :=
      continuous_spatialPart4.norm.comp_continuousOn hpos_cd.continuousOn
    have h1 : IsOpen {p ∈ A.𝒟_open | (patchPos4 A.Z p) 0 < 0} :=
      hc0.isOpen_inter_preimage A.h𝒟_open isOpen_Iio
    have h2 : IsOpen {p ∈ A.𝒟_open |
        ‖spatialPart4 (patchPos4 A.Z p)‖ + (patchPos4 A.Z p) 0 < 0} :=
      (hcsp.add hc0).isOpen_inter_preimage A.h𝒟_open isOpen_Iio
    have hO_eq : O_seg =
        {p ∈ A.𝒟_open | (patchPos4 A.Z p) 0 < 0} ∩
          {p ∈ A.𝒟_open | ‖spatialPart4 (patchPos4 A.Z p)‖ + (patchPos4 A.Z p) 0 < 0} := by
      ext p
      change (p ∈ A.𝒟_open ∧ (patchPos4 A.Z p) 0 < 0 ∧
          ‖spatialPart4 (patchPos4 A.Z p)‖ < -(patchPos4 A.Z p) 0) ↔
        (p ∈ A.𝒟_open ∧ (patchPos4 A.Z p) 0 < 0) ∧
          (p ∈ A.𝒟_open ∧ ‖spatialPart4 (patchPos4 A.Z p)‖ + (patchPos4 A.Z p) 0 < 0)
      constructor
      · rintro ⟨hp, hlt0, hnorm⟩; exact ⟨⟨hp, hlt0⟩, ⟨hp, by linarith only [hnorm]⟩⟩
      · rintro ⟨⟨hp, hlt0⟩, ⟨_, hsum⟩⟩; exact ⟨hp, hlt0, by linarith only [hsum]⟩
    rw [hO_eq]
    exact h1.inter h2
  have hO_seg_to_adm : ∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) A.a)
      {s : ℝ} (_hs : 0 ≤ s),
      (∀ τ ∈ Icc 0 s, (τ, y) ∈ O_seg) → s ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
    intro y hy s hs hseg_O
    have hy_adm := A.hball_Y y hy
    obtain ⟨_, _, hge_a, _⟩ :=
      patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
        A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_adm hs (fun τ hτ => (hseg_O τ hτ).1)
    refine ⟨hs, fun τ hτ => ⟨(hseg_O τ hτ).1, ?_, (hseg_O τ hτ).2.1, (hseg_O τ hτ).2.2.le⟩⟩
    linarith [hge_a τ hτ, A.ha_le_R]
  -- 1. Basic `patchRayAdmSet` & `L` bounds on `closedBall 0 A.a`.
  have hbasic : ∀ y ∈ Metric.closedBall (0 : Vec3) A.a,
      (0 : ℝ) ∈ patchRayAdmSet R A.𝒟_open A.Z y ∧
      (∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ∈ patchRayAdmSet R A.𝒟_open A.Z y →
        s₁ ∈ patchRayAdmSet R A.𝒟_open A.Z y) ∧
      BddAbove (patchRayAdmSet R A.𝒟_open A.Z y) ∧
      0 ≤ L y ∧ L y ≤ Λ * A.a := by
    intro y hy_cb
    have hy_adm := A.hball_Y y hy_cb
    have hp0 : patchPos4 A.Z (0, y) = mkSpacetimePt4 (-A.a) y := (hinit0 y hy_adm).1
    have h0_mem : (0 : ℝ) ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
      refine ⟨le_rfl, fun τ hτ => ?_⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      refine ⟨(A.hZ_zero y hy_adm).1, ?_⟩
      rw [hp0]
      exact ⟨by simp; linarith [A.ha_le_R], by simp; linarith [A.ha_pos],
        by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_cb⟩
    have hdown : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ∈ patchRayAdmSet R A.𝒟_open A.Z y →
        s₁ ∈ patchRayAdmSet R A.𝒟_open A.Z y := fun hs₁ h12 hs₂ =>
      ⟨hs₁, fun τ hτ => hs₂.2 τ ⟨hτ.1, le_trans hτ.2 h12⟩⟩
    have hbdd : BddAbove (patchRayAdmSet R A.𝒟_open A.Z y) :=
      ⟨Λ * A.a, fun s hs => (A.hray_bounds hy_cb hs.1 hs.2).1.le⟩
    have hL_nn : 0 ≤ L y := le_csSup hbdd h0_mem
    have hL_le : L y ≤ Λ * A.a := csSup_le ⟨0, h0_mem⟩ fun s hs =>
      (A.hray_bounds hy_cb hs.1 hs.2).1.le
    exact ⟨h0_mem, hdown, hbdd, hL_nn, hL_le⟩
  -- 2. `L y = 0` on `‖y‖ = A.a`.
  have hrim : ∀ y : Vec3, ‖y‖ = A.a → L y = 0 := by
    intro y hy_norm
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) A.a := by
      simp [Metric.mem_closedBall, hy_norm]
    obtain ⟨h0_mem, _, _, hL_nn, _⟩ := hbasic y hy_cb
    refine le_antisymm (csSup_le ⟨0, h0_mem⟩ fun s hs => ?_) hL_nn
    by_contra hs_pos
    have hpos : 0 < s := lt_of_not_ge hs_pos
    have hy_ball := (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
      A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy_cb hpos hs.2).2.1
    rw [Metric.mem_ball, dist_zero_right, hy_norm] at hy_ball
    exact lt_irrefl _ hy_ball
  -- 3. `0 < L y` and `[0, L y)` properties on `y ∈ ball 0 A.a`.
  have hint_ball : ∀ y ∈ Metric.ball (0 : Vec3) A.a,
      0 < L y ∧
      (∀ s ∈ Ico 0 (L y), s ∈ patchRayAdmSet R A.𝒟_open A.Z y) ∧
      (∀ s ∈ Ioo 0 (L y), patchPos4 A.Z (s, y) ∈ fullOpenCone4 A.a) := by
    intro y hy_ball
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) A.a := Metric.ball_subset_closedBall hy_ball
    have hy_adm := A.hball_Y y hy_cb
    obtain ⟨_, hdown, hbdd, _, _⟩ := hbasic y hy_cb
    have h0_in_O : ((0 : ℝ), y) ∈ O_seg := by
      have hp0 := (hinit0 y hy_adm).1
      refine ⟨(A.hZ_zero y hy_adm).1, ?_, ?_⟩
      · rw [hp0, mkSpacetimePt4_zero]; linarith [A.ha_pos]
      · rw [hp0, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, neg_neg]
        simpa [Metric.mem_ball] using hy_ball
    obtain ⟨δ, hδ_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_seg_open (0, y) h0_in_O
    have hs₀_mem : δ / 2 ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
      refine hO_seg_to_adm hy_cb (by positivity) fun τ hτ => hball_O ?_
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_of_nonneg hτ.1, dist_self]
      exact max_lt (lt_of_le_of_lt hτ.2 (half_lt_self hδ_pos)) hδ_pos
    have hL_pos : 0 < L y := lt_of_lt_of_le (half_pos hδ_pos) (le_csSup hbdd hs₀_mem)
    have hIco_adm : ∀ s ∈ Ico 0 (L y), s ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
      intro s hs
      obtain ⟨s₁, hs₁_mem, hs_lt⟩ := exists_lt_of_lt_csSup ⟨0, (hbasic y hy_cb).1⟩ hs.2
      exact hdown hs.1 hs_lt.le hs₁_mem
    have hIoo_full : ∀ s ∈ Ioo 0 (L y), patchPos4 A.Z (s, y) ∈ fullOpenCone4 A.a := by
      intro s hs
      obtain ⟨s₁, hs₁_mem, hs_lt⟩ := exists_lt_of_lt_csSup ⟨0, (hbasic y hy_cb).1⟩ hs.2
      exact (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
        A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy_cb (lt_trans hs.1 hs_lt) hs₁_mem.2).2.2
        s ⟨hs.1, hs_lt⟩
    exact ⟨hL_pos, hIco_adm, hIoo_full⟩
  -- 4. Equivalence characterization of `𝒟_full`.
  have hfull_iff : ∀ p : ℝ × Vec3,
      p ∈ 𝒟_full ↔
        0 < p.1 ∧ p.2 ∈ Metric.closedBall (0 : Vec3) A.a ∧
        p.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p.2 ∧
        patchPos4 A.Z p ∈ fullOpenCone4 A.a := by
    rintro ⟨s, y⟩
    constructor
    · rintro ⟨hs_pos, hy_ball, hs_lt⟩
      obtain ⟨_, hIco, hIoo⟩ := hint_ball y hy_ball
      exact ⟨hs_pos, Metric.ball_subset_closedBall hy_ball,
        hIco s ⟨hs_pos.le, hs_lt⟩, hIoo s ⟨hs_pos, hs_lt⟩⟩
    · rintro ⟨hs_pos, hy_cb, hs_adm, hq_full⟩
      have hy_ball := (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
        A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy_cb hs_pos hs_adm.2).2.1
      have hp_O : (s, y) ∈ O_seg :=
        ⟨(hs_adm.2 s ⟨hs_pos.le, le_rfl⟩).1, hq_full.2.1, hq_full.2.2⟩
      obtain ⟨δ, hδ_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_seg_open (s, y) hp_O
      have hs_plus : s + δ / 2 ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
        refine hO_seg_to_adm hy_cb (by linarith) fun τ hτ => ?_
        by_cases hτs : τ < s
        · have hno := (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
            A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy_cb hs_pos hs_adm.2).1
            τ ⟨hτ.1, hτs⟩
          have hc := hs_adm.2 τ ⟨hτ.1, hτs.le⟩
          exact ⟨hc.1, hc.2.2.1, hno⟩
        · have hge : s ≤ τ := le_of_not_gt hτs
          refine hball_O ?_
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge),
            dist_self]
          exact max_lt (by linarith [hτ.2, half_lt_self hδ_pos]) hδ_pos
      refine ⟨hs_pos, hy_ball, lt_of_lt_of_le (by linarith) (le_csSup (hbasic y hy_cb).2.2.1 hs_plus)⟩
  -- 5. `𝒟_full ⊆ A.𝒟_open` and openness of `𝒟_full` and `patchTruncDomain`.
  have hfull_sub : 𝒟_full ⊆ A.𝒟_open := by
    intro p hp
    have h := (hfull_iff p).mp hp
    exact (h.2.2.1.2 p.1 ⟨h.1.le, le_rfl⟩).1
  have hfull_open : IsOpen 𝒟_full := by
    rw [Metric.isOpen_iff]
    rintro ⟨s₀, y₀⟩ hp₀
    rcases hp₀ with ⟨hs₀_pos, hy₀_ball, hs₀_lt⟩
    have hy₀_cb : y₀ ∈ Metric.closedBall (0 : Vec3) A.a := Metric.ball_subset_closedBall hy₀_ball
    obtain ⟨s₁, hs₁_adm, hs₀_lt_s₁⟩ :=
      exists_lt_of_lt_csSup ⟨0, (hbasic y₀ hy₀_cb).1⟩ hs₀_lt
    let s_mid : ℝ := (s₀ + s₁) / 2
    have hs₀_lt_mid : s₀ < s_mid := by dsimp only [s_mid]; linarith
    have hmid_lt_s₁ : s_mid < s₁ := by dsimp only [s_mid]; linarith
    have hseg_O : ∀ τ ∈ Icc 0 s_mid, (τ, y₀) ∈ O_seg := by
      intro τ hτ
      have hno := (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
        A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy₀_cb (lt_trans hs₀_pos hs₀_lt_s₁)
        hs₁_adm.2).1 τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hmid_lt_s₁⟩
      have hc := hs₁_adm.2 τ ⟨hτ.1, (lt_of_le_of_lt hτ.2 hmid_lt_s₁).le⟩
      exact ⟨hc.1, hc.2.2.1, hno⟩
    have hrad_ex : ∀ τ : Icc (0 : ℝ) s_mid,
        ∃ r_τ : ℝ, 0 < r_τ ∧ Metric.ball (τ.1, y₀) r_τ ⊆ O_seg := fun τ =>
      Metric.isOpen_iff.mp hO_seg_open (τ.1, y₀) (hseg_O τ.1 τ.2)
    choose r_fn hr_pos hr_sub using hrad_ex
    have hcover : Icc (0 : ℝ) s_mid ⊆
        ⋃ τ : Icc (0 : ℝ) s_mid, Metric.ball τ.1 (r_fn τ / 2) := by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨t, ht⟩))⟩
    obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun τ : Icc (0 : ℝ) s_mid => Metric.ball τ.1 (r_fn τ / 2))
      (fun _ => Metric.isOpen_ball) hcover
    have hmid_pos : 0 < s_mid := lt_trans hs₀_pos hs₀_lt_mid
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      subst hF_empty
      have h0 : (0 : ℝ) ∈ Icc 0 s_mid := ⟨le_rfl, hmid_pos.le⟩
      simpa using hF_cov h0
    let r_min : ℝ := F.inf' hF_ne (fun τ => r_fn τ / 2)
    have hr_min_pos : 0 < r_min :=
      (Finset.lt_inf'_iff hF_ne).mpr fun τ _ => half_pos (hr_pos τ)
    obtain ⟨δ_y, hδy_pos, hball_y⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y₀ hy₀_ball
    let δ : ℝ := min (min (s₀ / 2) ((s_mid - s₀) / 2)) (min δ_y r_min)
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min (half_pos hs₀_pos) (half_pos (sub_pos.mpr hs₀_lt_mid)))
        (lt_min hδy_pos hr_min_pos)
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨s, y⟩ hdist
    rw [Metric.mem_ball, Prod.dist_eq] at hdist
    have hds : dist s s₀ < δ := lt_of_le_of_lt (le_max_left _ _) hdist
    have hdy : dist y y₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
    have hds1 : |s - s₀| < s₀ / 2 :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hds)
        (le_trans (min_le_left _ _) (min_le_left _ _))
    have hds2 : |s - s₀| < (s_mid - s₀) / 2 :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hds)
        (le_trans (min_le_left _ _) (min_le_right _ _))
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hds1).1]
    have hs_lt_mid : s < s_mid := by linarith [(abs_lt.mp hds2).2]
    have hy_in_ball : y ∈ Metric.ball (0 : Vec3) A.a :=
      hball_y (lt_of_lt_of_le hdy (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hdy_rmin : dist y y₀ < r_min :=
      lt_of_lt_of_le hdy (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmid_adm_y : s_mid ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
      refine hO_seg_to_adm (Metric.ball_subset_closedBall hy_in_ball) hmid_pos.le fun τ hτ => ?_
      have hcov_τ := hF_cov hτ
      rw [mem_iUnion₂] at hcov_τ
      obtain ⟨τ_i, hτi_F, hτ_in⟩ := hcov_τ
      have hrmin_le : r_min ≤ r_fn τ_i / 2 := Finset.inf'_le _ hτi_F
      have hhalf_lt : r_fn τ_i / 2 < r_fn τ_i := half_lt_self (hr_pos τ_i)
      refine hr_sub τ_i ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_trans (Metric.mem_ball.mp hτ_in) hhalf_lt)
        (lt_trans (lt_of_lt_of_le hdy_rmin hrmin_le) hhalf_lt)
    exact ⟨hs_pos, hy_in_ball,
      lt_of_lt_of_le hs_lt_mid
        (le_csSup (hbasic y (Metric.ball_subset_closedBall hy_in_ball)).2.2.1 hmid_adm_y)⟩
  have htrunc_props : ∀ r : ℝ,
      IsOpen (patchTruncDomain R A.a r A.𝒟_open A.Z) ∧
      (∀ p ∈ patchTruncDomain R A.a r A.𝒟_open A.Z,
        patchPos4 A.Z p ∈ truncatedOpenCone4 A.a r) := by
    intro r
    have hc0 : ContinuousOn (fun p => (patchPos4 A.Z p) 0) 𝒟_full :=
      ((coordCLM4 0).continuous.comp_continuousOn hpos_cd.continuousOn).mono hfull_sub
    have hopen_r : IsOpen (patchTruncDomain R A.a r A.𝒟_open A.Z) :=
      hc0.isOpen_inter_preimage hfull_open (isOpen_Iio (a := -r))
    refine ⟨hopen_r, fun p hp => ?_⟩
    have hf := ((hfull_iff p).mp hp.1).2.2.2
    exact ⟨hf.1, hp.2, hf.2.2⟩
  -- 6. Lateral-Exit vs. Tip Dichotomy on `ball 0 A.a`.
  have hdichot : ∀ y ∈ Metric.ball (0 : Vec3) A.a,
      ((L y, y) ∈ A.𝒟_open ∧
        patchPos4 A.Z (L y, y) ∈ shrinkingCone4 R ∧
        ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ = -(patchPos4 A.Z (L y, y)) 0) ∨
      Filter.Tendsto (fun s => patchPos4 A.Z (s, y)) (𝓝[<] (L y)) (nhds 0) := by
    intro y hy_ball
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) A.a := Metric.ball_subset_closedBall hy_ball
    obtain ⟨hL_pos, hIco_adm, _⟩ := hint_ball y hy_ball
    by_cases hex_r : ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ico 0 (L y), (patchPos4 A.Z (s, y)) 0 ≤ -r
    · left
      obtain ⟨r₀, hr₀_pos, hr₀_bd⟩ := hex_r
      let r₁ : ℝ := min A.a r₀
      have hr₁_pos : 0 < r₁ := lt_min A.ha_pos hr₀_pos
      have hr₁_le : r₁ ≤ A.a := min_le_left _ _
      have hstrip := A.hZ_cont_strip hy_cb hr₁_pos hr₁_le hL_pos fun s hs =>
        ⟨(hIco_adm s hs).2 s ⟨hs.1, le_rfl⟩ |>.1,
         (hIco_adm s hs).2 s ⟨hs.1, le_rfl⟩ |>.2,
         le_trans (hr₀_bd s hs) (neg_le_neg (min_le_right A.a r₀))⟩
      have hL_adm : L y ∈ patchRayAdmSet R A.𝒟_open A.Z y := by
        refine ⟨hL_pos.le, fun τ hτ => ?_⟩
        by_cases hτL : τ = L y
        · subst hτL; exact ⟨hstrip.1, hstrip.2.1⟩
        · have hlt : τ < L y := lt_of_le_of_ne hτ.2 hτL
          exact (hIco_adm τ ⟨hτ.1, hlt⟩).2 τ ⟨hτ.1, le_rfl⟩
      refine ⟨hstrip.1, hstrip.2.1, ?_⟩
      refine le_antisymm hstrip.2.1.2.2 ?_
      by_contra hlt_lat
      have hlt' : ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ < -(patchPos4 A.Z (L y, y)) 0 :=
        lt_of_not_ge hlt_lat
      have hL_gt_a : -A.a < (patchPos4 A.Z (L y, y)) 0 :=
        (patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
          A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y y hy_cb) hL_pos.le
          (fun τ hτ => (hL_adm.2 τ hτ).1)).2.2.2 (L y) ⟨hL_pos, le_rfl⟩
      have hL_in_full : (L y, y) ∈ 𝒟_full :=
        (hfull_iff (L y, y)).mpr
          ⟨hL_pos, hy_cb, hL_adm, ⟨hL_gt_a, hstrip.2.1.2.1, hlt'⟩⟩
      exact lt_irrefl (L y) hL_in_full.2.2
    · right
      push Not at hex_r
      rw [Metric.tendsto_nhds]
      intro ε hε_pos
      obtain ⟨s₀, hs₀_Ico, hs₀_gt⟩ := hex_r (ε / 2) (half_pos hε_pos)
      filter_upwards [Ioo_mem_nhdsLT hs₀_Ico.2] with s hs
      have hs_Ico : s ∈ Ico 0 (L y) := ⟨le_trans hs₀_Ico.1 hs.1.le, hs.2⟩
      have hs_adm := hIco_adm s hs_Ico
      have hmono_t : (patchPos4 A.Z (s₀, y)) 0 < (patchPos4 A.Z (s, y)) 0 := by
        have hstrict :=
          (patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
            A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y y hy_cb) hs_Ico.1
            (fun τ hτ => (hs_adm.2 τ hτ).1))
        -- Apply on `[0, s]` with `s₀ < s`:
        have h0s₀ : s₀ ∈ Icc 0 s := ⟨hs₀_Ico.1, hs.1.le⟩
        have h0s : s ∈ Icc 0 s := ⟨hs_Ico.1, le_rfl⟩
        obtain ⟨hU0_p, hcomp_p, _, _⟩ := hstrict
        have hcont_t : ContinuousOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
          fun τ hτ => ((hcomp_p τ hτ 0).hasDerivWithinAt).continuousWithinAt
        have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_t fun τ hτ => by
          rw [(hcomp_p τ (interior_subset hτ) 0).deriv]
          exact hU0_p τ (interior_subset hτ)
        exact hsm h0s₀ h0s hs.1
      have hq_cone := (hs_adm.2 s ⟨hs_Ico.1, le_rfl⟩).2
      have ht_lt0 : (patchPos4 A.Z (s, y)) 0 < 0 := hq_cone.2.1
      have ht_gt : -(ε / 2) < (patchPos4 A.Z (s, y)) 0 := lt_trans hs₀_gt hmono_t
      have hsp_le : ‖spatialPart4 (patchPos4 A.Z (s, y))‖ ≤ -(patchPos4 A.Z (s, y)) 0 :=
        hq_cone.2.2
      rw [dist_zero_right]
      let q := patchPos4 A.Z (s, y)
      have hq_norm_sq : ‖q‖ ^ 2 = (q 0) ^ 2 + ‖spatialPart4 q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
          Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, spatialPart4_apply,
          fin4_add_one_zero, fin4_add_one_one, fin4_add_one_two]
        ring
      have hq_sq_lt : ‖q‖ ^ 2 < ε ^ 2 := by
        have h1 : (-q 0) < ε / 2 := by linarith only [ht_gt]
        have h2 : 0 < -q 0 := neg_pos.mpr ht_lt0
        have hsp_sq : ‖spatialPart4 q‖ ^ 2 ≤ (-q 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsp_le 2
        have ht_sq : (-q 0) ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ h1 h2.le (by decide)
        nlinarith only [hq_norm_sq, hsp_sq, ht_sq, hε_pos]
      exact lt_of_pow_lt_pow_left₀ 2 hε_pos.le hq_sq_lt
  exact ⟨hbasic, hrim, hint_ball, hfull_iff, ⟨hfull_sub, hfull_open, htrunc_props⟩, hdichot⟩

/-- Helper lemma: properness of `patchPos4 A.Z` restricted to `patchTruncDomain R A.a r A.𝒟_open A.Z`
over every compact subset `K ⊆ truncatedOpenCone4 A.a r` (`0 < r < A.a`). -/
lemma patchPos4_proper_on_trunc {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {r : ℝ} (hr_pos : 0 < r) (hra : r < A.a)
    {K : Set SpacetimePt4} (hK_comp : IsCompact K) (hK_sub : K ⊆ truncatedOpenCone4 A.a r) :
    IsCompact (patchTruncDomain R A.a r A.𝒟_open A.Z ∩ (patchPos4 A.Z) ⁻¹' K) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hC_pos : 0 < A.C_boot := lt_of_lt_of_le zero_lt_one A.hC_boot
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hbasic, _, _, hfull_iff, _, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  have htime_upper : ∀ {p : ℝ × Vec3},
      p ∈ patchTruncDomain R A.a r A.𝒟_open A.Z →
      (patchPos4 A.Z p) 0 - (-A.a) ≤
        (Λ * A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)) * p.1 := by
    rintro ⟨s, y⟩ hp
    have hf := (hfull_iff (s, y)).mp hp.1
    have hy_cb := hf.2.1
    have hs_adm := hf.2.2.1
    have hy_adm := A.hball_Y y hy_cb
    have hp0_y := (hinit0 y hy_adm).1
    have hfr0_y := (hinit0 y hy_adm).2.1
    have hz0_pos : (state20Pos (A.Z (0, y))) 0 = -A.a := by
      change (patchPos4 A.Z (0, y)) 0 = -A.a; rw [hp0_y, mkSpacetimePt4_zero]
    have hz0_vel : state20Frame (A.Z (0, y)) 0 =
        admObserverVec4 (dev.pullbackMetric Φ) (state20Pos (A.Z (0, y))) := by
      change patchFrame4 A.Z (0, y) 0 =
        admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (0, y))
      rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
    have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W.toShrinkingVacuumEndWindow4
      A.ha_pos A.ha_le_R hf.1.le hz0_pos hz0_vel
      (fun τ hτ => (hs_adm.2 τ hτ).2)
      (fun τ hτ => (A.hZ_ode (τ, y) (hs_adm.2 τ hτ).1).hasDerivWithinAt)
    obtain ⟨hU0_p, hcomp_p, _, _⟩ :=
      patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
        A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_adm hf.1.le
        (fun τ hτ => (hs_adm.2 τ hτ).1)
    have hcont_t : ContinuousOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
      fun τ hτ => ((hcomp_p τ hτ 0).hasDerivWithinAt).continuousWithinAt
    have hmono_t : MonotoneOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
      (strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_t fun τ hτ => by
        rw [(hcomp_p τ (interior_subset hτ) 0).deriv]
        exact hU0_p τ (interior_subset hτ)).monotoneOn
    let M_r : ℝ := Λ * A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)
    let φ_u : ℝ → ℝ := fun τ => M_r * τ - (patchPos4 A.Z (τ, y)) 0
    have hφ_cont : ContinuousOn φ_u (Icc 0 s) :=
      ((continuousOn_id.const_mul M_r).sub hcont_t)
    have hφ_d : ∀ τ ∈ interior (Icc 0 s),
        HasDerivWithinAt φ_u
          (M_r - patchFrame4 A.Z (τ, y) 0 0) (interior (Icc 0 s)) τ := by
      intro τ hτ
      have hc := interior_subset hτ
      have hd1 := ((hasDerivAt_id τ).const_mul M_r).congr_deriv (mul_one M_r)
      exact hd1.hasDerivWithinAt.sub ((hcomp_p τ hc 0).hasDerivWithinAt)
    have hφ_nn : ∀ τ ∈ interior (Icc 0 s), 0 ≤ M_r - patchFrame4 A.Z (τ, y) 0 0 := by
      intro τ hτ
      have hc := interior_subset hτ
      have hsub_adm : τ ∈ patchRayAdmSet R A.𝒟_open A.Z y :=
        (hbasic y hy_cb).2.1 hc.1 hc.2 hs_adm
      have hrb := A.hray_bounds hy_cb hc.1 hsub_adm.2
      have hb_le : - dotProduct (patchFrame4 A.Z (τ, y) 0)
            (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
              (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)))) ≤
          A.C_boot * (R / (-(patchPos4 A.Z (τ, y)) 0)) ^ ((1 : ℝ) / 10000) := hrb.2.2.2.2.1
      have hb_eq_nU := (hb_all τ hc).2.1
      have hqτ_cone := (hs_adm.2 τ hc).2
      have hn_ge : Λ⁻¹ ≤ admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) :=
        (W.lapse_bounds (patchPos4 A.Z (τ, y)) hqτ_cone).2.1
      have hn_pos : 0 < admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) :=
        lt_of_lt_of_le (inv_pos.mpr hΛ_pos) hn_ge
      have hqτ_le_s : (patchPos4 A.Z (τ, y)) 0 ≤ (patchPos4 A.Z (s, y)) 0 :=
        hmono_t hc ⟨hf.1.le, le_rfl⟩ hc.2
      have hr_le_neg : r ≤ -(patchPos4 A.Z (τ, y)) 0 := by
        have hlt_r : (patchPos4 A.Z (s, y)) 0 < -r := hp.2
        linarith only [hqτ_le_s, hlt_r]
      have hneg_pos : 0 < -(patchPos4 A.Z (τ, y)) 0 := lt_of_lt_of_le hr_pos hr_le_neg
      have hRr_le : R / (-(patchPos4 A.Z (τ, y)) 0) ≤ R / r :=
        div_le_div_of_nonneg_left hR.le hr_pos hr_le_neg
      have hrpow_le : (R / (-(patchPos4 A.Z (τ, y)) 0)) ^ ((1 : ℝ) / 10000) ≤
          (R / r) ^ ((1 : ℝ) / 10000) :=
        Real.rpow_le_rpow (by positivity) hRr_le (by norm_num)
      have hU0_eq : patchFrame4 A.Z (τ, y) 0 0 =
          (- dotProduct (patchFrame4 A.Z (τ, y) 0)
            (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
              (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))))) /
            admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) := by
        have heq : - dotProduct (patchFrame4 A.Z (τ, y) 0)
            (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
              (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)))) =
            admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) *
              patchFrame4 A.Z (τ, y) 0 0 := hb_eq_nU
        rw [heq, mul_div_cancel_left₀ _ hn_pos.ne']
      have hU0_le : patchFrame4 A.Z (τ, y) 0 0 ≤ M_r := by
        have hRr_rpow_pos : 0 < (R / r) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_pos_of_pos (div_pos hR hr_pos) _
        rw [hU0_eq]
        calc _ ≤ (A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)) / Λ⁻¹ :=
              div_le_div₀ (by positivity)
                (le_trans hb_le (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le))
                (inv_pos.mpr hΛ_pos) hn_ge
          _ = M_r := by dsimp only [M_r]; rw [div_inv_eq_mul]; ring
      linarith only [hU0_le]
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hφ_cont hφ_d hφ_nn
      ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le
    dsimp only [φ_u] at hle
    rw [hp0_y, mkSpacetimePt4_zero, mul_zero, zero_sub] at hle
    linarith only [hle]
  let D_r := patchTruncDomain R A.a r A.𝒟_open A.Z
  let S_K := D_r ∩ (patchPos4 A.Z) ⁻¹' K
  have hbdd_SK : Bornology.IsBounded S_K := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × Vec3) |>.mpr
      ⟨max (Λ * A.a) A.a, fun p hp => ?_⟩
    rcases hp with ⟨⟨⟨hs_pos, hy_ball, hs_lt⟩, _⟩, _⟩
    have hy_cb := Metric.ball_subset_closedBall hy_ball
    have hL_le := (hbasic p.2 hy_cb).2.2.2.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hs_pos.le]
    exact max_le (le_trans (le_trans hs_lt.le hL_le) (le_max_left _ _))
      (le_trans (by simpa [Metric.mem_closedBall] using hy_cb) (le_max_right _ _))
  refine Metric.isCompact_of_isClosed_isBounded ?_ hbdd_SK
  refine isClosed_of_closure_subset fun p_lim hp_lim_cl => ?_
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hp_lim_cl
  have hK_ne : K.Nonempty := ⟨patchPos4 A.Z (u 0), (hu_mem 0).2⟩
  have hc_K : ContinuousOn (fun q : SpacetimePt4 => q 0) K :=
    (coordCLM4 0).continuous.continuousOn
  obtain ⟨q_min, hq_min_K, hq_min_le⟩ := hK_comp.exists_isMinOn hK_ne hc_K
  have hq_min_gt : -A.a < q_min 0 := (hK_sub hq_min_K).1
  let M_r : ℝ := Λ * A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)
  have hMr_pos : 0 < M_r := by
    dsimp only [M_r]
    have h1 := Real.rpow_pos_of_pos (div_pos hR hr_pos) ((1 : ℝ) / 10000)
    positivity
  have hs_lower : ∀ n : ℕ, (q_min 0 - (-A.a)) / M_r ≤ (u n).1 := by
    intro n
    have h1 := htime_upper (hu_mem n).1
    have h2 : q_min 0 ≤ (patchPos4 A.Z (u n)) 0 := hq_min_le (hu_mem n).2
    have h3 : q_min 0 - (-A.a) ≤ M_r * (u n).1 := by linarith only [h1, h2]
    exact (div_le_iff₀ hMr_pos).mpr (by linarith only [h3])
  have hut1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p_lim.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_tend
  have hut2 : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds p_lim.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_tend
  have hs_lim_pos : 0 < p_lim.1 :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hq_min_gt) hMr_pos)
      (ge_of_tendsto' hut1 hs_lower)
  have hy_lim_cb : p_lim.2 ∈ Metric.closedBall (0 : Vec3) A.a :=
    Metric.isClosed_closedBall.mem_of_tendsto hut2
      (Filter.Eventually.of_forall fun n =>
        Metric.ball_subset_closedBall (hu_mem n).1.1.2.1)
  let A_set : Set ℝ :=
    {σ ∈ Icc 0 p_lim.1 | ∀ τ ∈ Icc 0 σ,
      (τ, p_lim.2) ∈ A.𝒟_open ∧
      patchPos4 A.Z (τ, p_lim.2) ∈ shrinkingCone4 R ∧
      (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r}
  have h0_A : (0 : ℝ) ∈ A_set := by
    have hy_adm := A.hball_Y p_lim.2 hy_lim_cb
    have hp0 := (hinit0 p_lim.2 hy_adm).1
    refine ⟨⟨le_rfl, hs_lim_pos.le⟩, fun τ hτ => ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    refine ⟨(A.hZ_zero p_lim.2 hy_adm).1, ?_, ?_⟩
    · rw [hp0]
      exact ⟨by simp; linarith [A.ha_le_R], by simp; linarith [A.ha_pos],
        by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_lim_cb⟩
    · rw [hp0, mkSpacetimePt4_zero]; linarith
  have hbdd_A : BddAbove A_set := ⟨p_lim.1, fun _ hσ => hσ.1.2⟩
  let σ_star : ℝ := sSup A_set
  have hσ_ge0 : 0 ≤ σ_star := le_csSup hbdd_A h0_A
  have hσ_le : σ_star ≤ p_lim.1 := csSup_le ⟨0, h0_A⟩ fun _ hσ => hσ.1.2
  have hσ_in_A : σ_star ∈ A_set := by
    by_cases hσ0 : σ_star = 0
    · rwa [hσ0]
    · have hσ_pos : 0 < σ_star := lt_of_le_of_ne hσ_ge0 (Ne.symm hσ0)
      have hIco : ∀ τ ∈ Ico 0 σ_star,
          (τ, p_lim.2) ∈ A.𝒟_open ∧
          state20Pos (A.Z (τ, p_lim.2)) ∈ shrinkingCone4 R ∧
          (state20Pos (A.Z (τ, p_lim.2))) 0 ≤ -r := by
        intro τ hτ
        obtain ⟨σ, hσ_A, hτ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_A⟩ hτ.2
        exact hσ_A.2 τ ⟨hτ.1, hτ_lt.le⟩
      have hend := A.hZ_cont_strip hy_lim_cb hr_pos hra.le hσ_pos hIco
      refine ⟨⟨hσ_ge0, hσ_le⟩, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = σ_star
      · subst hτ_eq; exact hend
      · exact hIco τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩
  have hσ_eq : σ_star = p_lim.1 := by
    refine le_antisymm hσ_le ?_
    by_contra hlt_lim
    have hlt' : σ_star < p_lim.1 := lt_of_not_ge hlt_lim
    obtain ⟨δ, hδ_pos, hball_D⟩ :=
      Metric.isOpen_iff.mp A.h𝒟_open (σ_star, p_lim.2)
        (hσ_in_A.2 σ_star ⟨hσ_ge0, le_rfl⟩).1
    let η : ℝ := min (δ / 2) ((p_lim.1 - σ_star) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt'))
    have hη_in_A : σ_star + η ∈ A_set := by
      refine ⟨⟨by linarith, by dsimp only [η]; linarith [min_le_right (δ / 2) ((p_lim.1 - σ_star) / 2)]⟩,
        fun τ hτ => ?_⟩
      by_cases hτσ : τ ≤ σ_star
      · exact hσ_in_A.2 τ ⟨hτ.1, hτσ⟩
      · have hgt : σ_star < τ := lt_of_not_ge hτσ
        have hτ_lt_lim : τ < p_lim.1 := by
          have h1 : η ≤ (p_lim.1 - σ_star) / 2 := min_le_right _ _
          linarith [hτ.2, h1]
        have hτ_in_D : (τ, p_lim.2) ∈ A.𝒟_open := by
          refine hball_D ?_
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hgt.le), dist_self]
          have h1 : η ≤ δ / 2 := min_le_left _ _
          exact max_lt (by linarith [hτ.2, h1, half_lt_self hδ_pos]) hδ_pos
        have hev_n : ∀ᶠ n in Filter.atTop,
            τ < (u n).1 ∧ (τ, (u n).2) ∈ A.𝒟_open := by
          filter_upwards [(tendsto_order.mp hut1).1 τ hτ_lt_lim,
            hut2.eventually (Metric.ball_mem_nhds p_lim.2 (half_pos hδ_pos))] with n hn_s hn_y
          refine ⟨hn_s, hball_D ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hgt.le)]
          have h1 : η ≤ δ / 2 := min_le_left _ _
          exact max_lt (by linarith [hτ.2, h1, half_lt_self hδ_pos])
            (lt_trans (Metric.mem_ball.mp hn_y) (half_lt_self hδ_pos))
        have hpos_cont : ContinuousAt (patchPos4 A.Z) (τ, p_lim.2) :=
          hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hτ_in_D)
        have htend_q : Filter.Tendsto (fun n => patchPos4 A.Z (τ, (u n).2))
            Filter.atTop (nhds (patchPos4 A.Z (τ, p_lim.2))) :=
          hpos_cont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hut2)
        have hev_strip : ∀ᶠ n in Filter.atTop,
            -R ≤ (patchPos4 A.Z (τ, (u n).2)) 0 ∧
            (patchPos4 A.Z (τ, (u n).2)) 0 ≤ -r ∧
            ‖spatialPart4 (patchPos4 A.Z (τ, (u n).2))‖ ≤ -(patchPos4 A.Z (τ, (u n).2)) 0 := by
          filter_upwards [hev_n] with n ⟨hn_s, _⟩
          have huf := (hfull_iff (u n)).mp (hu_mem n).1.1
          have hc := huf.2.2.1.2 τ ⟨hτ.1, hn_s.le⟩
          obtain ⟨hU0_n, hcomp_n, _, _⟩ :=
            patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
              A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y _ huf.2.1) huf.1.le
              (fun r' hr' => (huf.2.2.1.2 r' hr').1)
          have hcont_n : ContinuousOn (fun r' => (patchPos4 A.Z (r', (u n).2)) 0)
              (Icc 0 (u n).1) :=
            fun r' hr' => ((hcomp_n r' hr' 0).hasDerivWithinAt).continuousWithinAt
          have hmono_n := (strictMonoOn_of_deriv_pos (convex_Icc 0 (u n).1) hcont_n
            fun r' hr' => by
              rw [(hcomp_n r' (interior_subset hr') 0).deriv]
              exact hU0_n r' (interior_subset hr')).monotoneOn
          have hle_un : (patchPos4 A.Z (τ, (u n).2)) 0 ≤ (patchPos4 A.Z (u n)) 0 :=
            hmono_n ⟨hτ.1, hn_s.le⟩ ⟨huf.1.le, le_rfl⟩ hn_s.le
          exact ⟨hc.2.1, le_trans hle_un (hu_mem n).1.2.le, hc.2.2.2⟩
        have ht0_tend := (coordCLM4 0).continuous.continuousAt.tendsto.comp htend_q
        have hsp_tend := continuous_spatialPart4.norm.continuousAt.tendsto.comp htend_q
        have hge_R : -R ≤ (patchPos4 A.Z (τ, p_lim.2)) 0 :=
          ge_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.1)
        have hle_r : (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r :=
          le_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.2.1)
        have hsp_le : ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ ≤
            -(patchPos4 A.Z (τ, p_lim.2)) 0 := by
          have hdiff_nn : 0 ≤ -(patchPos4 A.Z (τ, p_lim.2)) 0 -
              ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ :=
            ge_of_tendsto (ht0_tend.neg.sub hsp_tend)
              (hev_strip.mono fun _ h => sub_nonneg.mpr h.2.2)
          linarith only [hdiff_nn]
        exact ⟨hτ_in_D, ⟨hge_R, lt_of_le_of_lt hle_r (by linarith), hsp_le⟩, hle_r⟩
    have hle_sup := le_csSup hbdd_A hη_in_A
    linarith only [hle_sup, hη_pos]
  rw [hσ_eq] at hσ_in_A
  have hp_lim_D : p_lim ∈ A.𝒟_open :=
    (hσ_in_A.2 p_lim.1 ⟨hs_lim_pos.le, le_rfl⟩).1
  have hq_lim_tend : Filter.Tendsto (fun n => patchPos4 A.Z (u n))
      Filter.atTop (nhds (patchPos4 A.Z p_lim)) :=
    (hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hp_lim_D)).tendsto.comp hu_tend
  have hq_lim_K : patchPos4 A.Z p_lim ∈ K :=
    hK_comp.isClosed.mem_of_tendsto hq_lim_tend
      (Filter.Eventually.of_forall fun n => (hu_mem n).2)
  have hq_lim_trunc : patchPos4 A.Z p_lim ∈ truncatedOpenCone4 A.a r := hK_sub hq_lim_K
  have hp_lim_adm : p_lim.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p_lim.2 :=
    ⟨hs_lim_pos.le, fun τ hτ => ⟨(hσ_in_A.2 τ hτ).1, (hσ_in_A.2 τ hτ).2.1⟩⟩
  have hp_lim_full : p_lim ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
    (hfull_iff p_lim).mpr ⟨hs_lim_pos, hy_lim_cb, hp_lim_adm,
      (truncatedOpenCone4_props hr_pos hra).2.2.2.2 hq_lim_trunc⟩
  exact ⟨⟨hp_lim_full, hq_lim_trunc.2.1⟩, hq_lim_K⟩

/-- **Truncated Properness, Surjectivity, and Multiplicity-One Global Bijectivity**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`Λ ≥ 2`) with anchor `A`:
1. for every `r ∈ (0, A.a)` and every compact `K ⊆ truncatedOpenCone4 A.a r`,
   `(patchTruncDomain R A.a r A.𝒟_open A.Z) ∩ (patchPos4 A.Z) ⁻¹' K` is compact;
2. for every `r ∈ (0, A.a)`, `Set.BijOn (patchPos4 A.Z) (patchTruncDomain R A.a r A.𝒟_open A.Z)
   (truncatedOpenCone4 A.a r)`;
3. globally across all slices up to `t = 0`,
   `Set.BijOn (patchPos4 A.Z) (patchFullDomain R A.a A.𝒟_open A.Z) (fullOpenCone4 A.a)`. -/
theorem patchPos4_proper_and_global_bijOn {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    (∀ {r : ℝ}, 0 < r → r < A.a →
      ∀ {K : Set SpacetimePt4}, IsCompact K → K ⊆ truncatedOpenCone4 A.a r →
        IsCompact (patchTruncDomain R A.a r A.𝒟_open A.Z ∩ (patchPos4 A.Z) ⁻¹' K)) ∧
    (∀ {r : ℝ}, 0 < r → r < A.a →
      Set.BijOn (patchPos4 A.Z)
        (patchTruncDomain R A.a r A.𝒟_open A.Z) (truncatedOpenCone4 A.a r)) ∧
    Set.BijOn (patchPos4 A.Z)
      (patchFullDomain R A.a A.𝒟_open A.Z) (fullOpenCone4 A.a) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hbasic, _, hint_ball, hfull_iff, ⟨hfull_sub, _, htrunc_props⟩, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  have hproper : ∀ {r : ℝ}, 0 < r → r < A.a →
      ∀ {K : Set SpacetimePt4}, IsCompact K → K ⊆ truncatedOpenCone4 A.a r →
        IsCompact (patchTruncDomain R A.a r A.𝒟_open A.Z ∩ (patchPos4 A.Z) ⁻¹' K) :=
    fun {_} hr_pos hra {_} hK_comp hK_sub =>
      patchPos4_proper_on_trunc dev hR hΛ W A hr_pos hra hK_comp hK_sub
  -- 2. Local homeomorphism at every `p ∈ 𝒟_trunc(r)` + clopen surjectivity + clopen `M₂ = ∅`.
  have htrunc_bij : ∀ {r : ℝ}, 0 < r → r < A.a →
      Set.BijOn (patchPos4 A.Z)
        (patchTruncDomain R A.a r A.𝒟_open A.Z) (truncatedOpenCone4 A.a r) := by
    intro r hr_pos hra
    let D_r := patchTruncDomain R A.a r A.𝒟_open A.Z
    let Ω_r := truncatedOpenCone4 A.a r
    obtain ⟨hD_r_open, hD_r_maps⟩ := htrunc_props r
    obtain ⟨hΩ_r_open, _, _, hΩ_r_conn, _⟩ := truncatedOpenCone4_props hr_pos hra
    -- Local `OpenPartialHomeomorph` around any `p ∈ D_r`.
    have hloc_homeo : ∀ p ∈ D_r, ∃ e_loc : OpenPartialHomeomorph (ℝ × Vec3) SpacetimePt4,
        (e_loc : ℝ × Vec3 → SpacetimePt4) = patchPos4 A.Z ∧
        p ∈ e_loc.source ∧ e_loc.source ⊆ D_r := by
      intro p hp
      have hf := (hfull_iff p).mp hp.1
      obtain ⟨DE_equiv, hstrict, _⟩ :=
        (A.hray_bounds hf.2.1 hf.1.le hf.2.2.1.2).2.2.2.2.2.2.2.2.2.2.2.1
      let e0 := hstrict.toOpenPartialHomeomorph (patchPos4 A.Z)
      let e_loc := e0.restrOpen D_r hD_r_open
      refine ⟨e_loc, rfl, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hp⟩,
        fun _ hx => hx.2⟩
    -- Surjectivity `E '' D_r = Ω_r` via clopenness in connected `Ω_r`.
    let Im_r : Set SpacetimePt4 := (patchPos4 A.Z) '' D_r
    have hIm_sub : Im_r ⊆ Ω_r := by
      rintro _ ⟨p, hp, rfl⟩; exact hD_r_maps p hp
    have hIm_open : IsOpen Im_r := by
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e_loc, he_coe, hp_src, hsrc_sub⟩ := hloc_homeo p hp
      have hp_tgt : patchPos4 A.Z p ∈ e_loc.target := by
        rw [← he_coe]; exact e_loc.map_source hp_src
      refine ⟨e_loc.target, ?_, e_loc.open_target, hp_tgt⟩
      intro q hq
      refine ⟨e_loc.symm q, hsrc_sub (e_loc.map_target hq), ?_⟩
      rw [← he_coe]; exact e_loc.right_inv hq
    have hIm_ne : Im_r.Nonempty := by
      have h0_ball : (0 : Vec3) ∈ Metric.ball (0 : Vec3) A.a :=
        Metric.mem_ball_self A.ha_pos
      obtain ⟨hL0_pos, _, _⟩ := hint_ball 0 h0_ball
      have hy0_adm := A.hball_Y 0 (Metric.ball_subset_closedBall h0_ball)
      have hp00 : patchPos4 A.Z (0, 0) = mkSpacetimePt4 (-A.a) 0 := (hinit0 0 hy0_adm).1
      have hc00 : ContinuousAt (fun s => (patchPos4 A.Z (s, 0)) 0) 0 := by
        have hc := ((coordCLM4 0).continuous.comp_continuousOn hpos_cd.continuousOn).continuousAt
          (A.h𝒟_open.mem_nhds (A.hZ_zero 0 hy0_adm).1)
        exact ContinuousAt.comp (g := fun p : ℝ × Vec3 => (patchPos4 A.Z p) 0)
          (f := fun s : ℝ => (s, (0 : Vec3))) hc (continuousAt_id.prodMk continuousAt_const)
      have hlt_r0 : (patchPos4 A.Z (0, 0)) 0 < -r := by
        rw [hp00, mkSpacetimePt4_zero]; linarith
      have hev_r : ∀ᶠ s in nhds (0 : ℝ), (patchPos4 A.Z (s, 0)) 0 < -r :=
        hc00.eventually (isOpen_Iio.mem_nhds hlt_r0)
      obtain ⟨δ, hδ_pos, hball_r⟩ := Metric.eventually_nhds_iff.mp hev_r
      let s_w : ℝ := min (patchStopTime R A.𝒟_open A.Z 0 / 2) (δ / 2)
      have hsw_pos : 0 < s_w := lt_min (half_pos hL0_pos) (half_pos hδ_pos)
      have hsw_lt_L : s_w < patchStopTime R A.𝒟_open A.Z 0 :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL0_pos)
      have hsw_lt_δ : dist s_w 0 < δ := by
        rw [dist_zero_right, Real.norm_of_nonneg hsw_pos.le]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      exact ⟨patchPos4 A.Z (s_w, 0), ⟨s_w, 0⟩,
        ⟨⟨hsw_pos, h0_ball, hsw_lt_L⟩, hball_r hsw_lt_δ⟩, rfl⟩
    have hIm_rel_closed : Ω_r ∩ closure Im_r ⊆ Im_r := by
      rintro q₀ ⟨hq₀_Ω, hq₀_cl⟩
      obtain ⟨δ₀, hδ₀_pos, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_r_open q₀ hq₀_Ω
      let K₀ := Metric.closedBall q₀ (δ₀ / 2)
      have hK₀_comp : IsCompact K₀ := isCompact_closedBall q₀ (δ₀ / 2)
      have hK₀_sub : K₀ ⊆ Ω_r := Subset.trans
        (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)) hball_Ω
      have hSK_comp : IsCompact (D_r ∩ (patchPos4 A.Z) ⁻¹' K₀) :=
        hproper hr_pos hra hK₀_comp hK₀_sub
      have hact_cont : ContinuousOn (patchPos4 A.Z) (D_r ∩ (patchPos4 A.Z) ⁻¹' K₀) :=
        hpos_cd.continuousOn.mono fun p hp => hfull_sub hp.1.1
      have himg_closed : IsClosed ((patchPos4 A.Z) '' (D_r ∩ (patchPos4 A.Z) ⁻¹' K₀)) :=
        (hSK_comp.image_of_continuousOn hact_cont).isClosed
      have hq₀_in_cl : q₀ ∈ closure ((patchPos4 A.Z) '' (D_r ∩ (patchPos4 A.Z) ⁻¹' K₀)) := by
        rw [Metric.mem_closure_iff] at hq₀_cl ⊢
        intro ε hε
        obtain ⟨q', hq'_Im, hdist⟩ := hq₀_cl (min ε (δ₀ / 2)) (lt_min hε (half_pos hδ₀_pos))
        rcases hq'_Im with ⟨p', hp'_Dr, rfl⟩
        have hp'_K₀ : patchPos4 A.Z p' ∈ K₀ := by
          rw [Metric.mem_closedBall, dist_comm]
          exact le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
        exact ⟨patchPos4 A.Z p', ⟨p', ⟨hp'_Dr, hp'_K₀⟩, rfl⟩,
          lt_of_lt_of_le hdist (min_le_left _ _)⟩
      rcases himg_closed.closure_eq ▸ hq₀_in_cl with ⟨p₀, ⟨hp₀_Dr, _⟩, rfl⟩
      exact ⟨p₀, hp₀_Dr, rfl⟩
    have hIm_eq : Im_r = Ω_r := by
      refine Subset.antisymm hIm_sub ?_
      by_contra hnot_sub
      obtain ⟨q_out, hq_out_Ω, hq_out_nIm⟩ := Set.not_subset.mp hnot_sub
      have hopen_compl : IsOpen (Ω_r \ closure Im_r) :=
        hΩ_r_open.sdiff isClosed_closure
      have hcov_Ω : Ω_r ⊆ Im_r ∪ (Ω_r \ closure Im_r) := by
        intro q hq
        by_cases hcl : q ∈ closure Im_r
        · exact Or.inl (hIm_rel_closed ⟨hq, hcl⟩)
        · exact Or.inr ⟨hq, hcl⟩
      have hne1 : (Ω_r ∩ Im_r).Nonempty := by
        rcases hIm_ne with ⟨q₁, hq₁⟩
        exact ⟨q₁, hIm_sub hq₁, hq₁⟩
      have hne2 : (Ω_r ∩ (Ω_r \ closure Im_r)).Nonempty := by
        refine ⟨q_out, hq_out_Ω, hq_out_Ω, ?_⟩
        intro hcl; exact hq_out_nIm (hIm_rel_closed ⟨hq_out_Ω, hcl⟩)
      rcases hΩ_r_conn.isPreconnected Im_r (Ω_r \ closure Im_r)
        hIm_open hopen_compl hcov_Ω hne1 hne2 with ⟨_, _, hqx2⟩
      exact hqx2.2.2 (subset_closure hqx2.1)
    -- Injectivity on `D_r` via clopenness of multiplicity-`≥ 2` locus `M₂` in connected `Ω_r`.
    let M₂ : Set SpacetimePt4 :=
      {q ∈ Ω_r | ∃ p₁ ∈ D_r, ∃ p₂ ∈ D_r, p₁ ≠ p₂ ∧
        patchPos4 A.Z p₁ = q ∧ patchPos4 A.Z p₂ = q}
    have hM₂_open : IsOpen M₂ := by
      rw [isOpen_iff_forall_mem_open]
      rintro q ⟨hq_Ω, p₁, hp₁, p₂, hp₂, hne12, heq1, heq2⟩
      obtain ⟨e₁, he₁_coe, hp₁_src, hsrc₁⟩ := hloc_homeo p₁ hp₁
      obtain ⟨e₂, he₂_coe, hp₂_src, hsrc₂⟩ := hloc_homeo p₂ hp₂
      obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hp₁_U₁, hp₂_U₂, hdisj_U⟩ :=
        t2_separation hne12
      let e₁' := e₁.restrOpen U₁ hU₁_open
      let e₂' := e₂.restrOpen U₂ hU₂_open
      let W_q := e₁'.target ∩ e₂'.target ∩ Ω_r
      have hW_open : IsOpen W_q := (e₁'.open_target.inter e₂'.open_target).inter hΩ_r_open
      have hq_W : q ∈ W_q := by
        have h1 : q ∈ e₁'.target := by
          rw [← heq1, ← he₁_coe]; exact e₁'.map_source ⟨hp₁_src, hp₁_U₁⟩
        have h2 : q ∈ e₂'.target := by
          rw [← heq2, ← he₂_coe]; exact e₂'.map_source ⟨hp₂_src, hp₂_U₂⟩
        exact ⟨⟨h1, h2⟩, hq_Ω⟩
      refine ⟨W_q, ?_, hW_open, hq_W⟩
      rintro q' ⟨⟨hq'₁, hq'₂⟩, hq'_Ω⟩
      have hm₁ := e₁'.map_target hq'₁
      have hm₂ := e₂'.map_target hq'₂
      refine ⟨hq'_Ω, e₁'.symm q', hsrc₁ hm₁.1, e₂'.symm q', hsrc₂ hm₂.1, ?_, ?_, ?_⟩
      · intro heq_symm
        exact Set.disjoint_left.mp hdisj_U hm₁.2 (heq_symm ▸ hm₂.2)
      · rw [← he₁_coe]; exact e₁'.right_inv hq'₁
      · rw [← he₂_coe]; exact e₂'.right_inv hq'₂
    have hM₂_rel_closed : Ω_r ∩ closure M₂ ⊆ M₂ := by
      rintro q₀ ⟨hq₀_Ω, hq₀_cl⟩
      obtain ⟨δ₀, hδ₀_pos, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_r_open q₀ hq₀_Ω
      let K₀ := Metric.closedBall q₀ (δ₀ / 2)
      have hK₀_comp : IsCompact K₀ := isCompact_closedBall q₀ (δ₀ / 2)
      have hK₀_sub : K₀ ⊆ Ω_r := Subset.trans
        (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)) hball_Ω
      have hSK_comp : IsCompact (D_r ∩ (patchPos4 A.Z) ⁻¹' K₀) :=
        hproper hr_pos hra hK₀_comp hK₀_sub
      obtain ⟨q_seq, hq_seq_M₂, hq_seq_tend⟩ := mem_closure_iff_seq_limit.mp hq₀_cl
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hq_seq_tend (δ₀ / 2) (half_pos hδ₀_pos)
      have hex_pair : ∀ n : ℕ, ∃ p₁ ∈ D_r ∩ (patchPos4 A.Z) ⁻¹' K₀,
          ∃ p₂ ∈ D_r ∩ (patchPos4 A.Z) ⁻¹' K₀,
          p₁ ≠ p₂ ∧ patchPos4 A.Z p₁ = q_seq (n + N₀) ∧ patchPos4 A.Z p₂ = q_seq (n + N₀) := by
        intro n
        obtain ⟨_, p₁, hp₁, p₂, hp₂, hne, he₁, he₂⟩ := hq_seq_M₂ (n + N₀)
        have hK_n : q_seq (n + N₀) ∈ K₀ := by
          rw [Metric.mem_closedBall]
          exact (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).le
        exact ⟨p₁, ⟨hp₁, by simp [he₁, hK_n]⟩, p₂, ⟨hp₂, by simp [he₂, hK_n]⟩, hne, he₁, he₂⟩
      choose p₁_seq hp₁_SK p₂_seq hp₂_SK hne_seq he₁_seq he₂_seq using hex_pair
      obtain ⟨p₁_lim, hp₁_lim_SK, φ₁, hφ₁_mono, hφ₁_tend⟩ :=
        hSK_comp.isSeqCompact hp₁_SK
      obtain ⟨p₂_lim, hp₂_lim_SK, φ₂, hφ₂_mono, hφ₂_tend⟩ :=
        hSK_comp.isSeqCompact (fun k => hp₂_SK (φ₁ k))
      let ψ : ℕ → ℕ := φ₁ ∘ φ₂
      have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
      have hp₁_ψ : Filter.Tendsto (p₁_seq ∘ ψ) Filter.atTop (nhds p₁_lim) :=
        hφ₁_tend.comp hφ₂_mono.tendsto_atTop
      have hp₂_ψ : Filter.Tendsto (p₂_seq ∘ ψ) Filter.atTop (nhds p₂_lim) := hφ₂_tend
      have hq_ψ : Filter.Tendsto (fun k => q_seq (ψ k + N₀)) Filter.atTop (nhds q₀) :=
        hq_seq_tend.comp
          (Filter.tendsto_atTop_mono (fun k => Nat.le_add_right (ψ k) N₀) hψ_mono.tendsto_atTop)
      have hc₁ : ContinuousAt (patchPos4 A.Z) p₁_lim :=
        hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hfull_sub hp₁_lim_SK.1.1))
      have hc₂ : ContinuousAt (patchPos4 A.Z) p₂_lim :=
        hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hfull_sub hp₂_lim_SK.1.1))
      have hE₁ : patchPos4 A.Z p₁_lim = q₀ := by
        have ht1 : Filter.Tendsto (patchPos4 A.Z ∘ p₁_seq ∘ ψ) Filter.atTop
            (nhds (patchPos4 A.Z p₁_lim)) := hc₁.tendsto.comp hp₁_ψ
        have heq_fn : (patchPos4 A.Z ∘ p₁_seq ∘ ψ) = fun k => q_seq (ψ k + N₀) := by
          funext k; exact he₁_seq (ψ k)
        rw [heq_fn] at ht1
        exact tendsto_nhds_unique ht1 hq_ψ
      have hE₂ : patchPos4 A.Z p₂_lim = q₀ := by
        have ht2 : Filter.Tendsto (patchPos4 A.Z ∘ p₂_seq ∘ ψ) Filter.atTop
            (nhds (patchPos4 A.Z p₂_lim)) := hc₂.tendsto.comp hp₂_ψ
        have heq_fn : (patchPos4 A.Z ∘ p₂_seq ∘ ψ) = fun k => q_seq (ψ k + N₀) := by
          funext k; exact he₂_seq (ψ k)
        rw [heq_fn] at ht2
        exact tendsto_nhds_unique ht2 hq_ψ
      have hlim_ne : p₁_lim ≠ p₂_lim := by
        intro heq_lim
        subst heq_lim
        obtain ⟨e_loc, he_coe, hp_src, _⟩ := hloc_homeo p₁_lim hp₁_lim_SK.1
        have hev1 := hp₁_ψ.eventually (e_loc.open_source.mem_nhds hp_src)
        have hev2 := hp₂_ψ.eventually (e_loc.open_source.mem_nhds hp_src)
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        have hinj := e_loc.injOn hk1 hk2
        rw [he_coe] at hinj
        exact hne_seq (ψ k) (hinj (by dsimp [Function.comp]; rw [he₁_seq, he₂_seq]))
      exact ⟨hq₀_Ω, p₁_lim, hp₁_lim_SK.1, p₂_lim, hp₂_lim_SK.1, hlim_ne, hE₁, hE₂⟩
    -- Multiplicity 1 near `((0 : ℝ), (0 : Vec3))` shows `M₂ ≠ Ω_r`, hence `M₂ = ∅`.
    have hM₂_not_all : ∃ q_star ∈ Ω_r, q_star ∉ M₂ := by
      have h0_cb : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) A.a :=
        Metric.mem_closedBall_self A.ha_pos.le
      have hy0_adm := A.hball_Y 0 h0_cb
      have hp00 : patchPos4 A.Z (0, 0) = mkSpacetimePt4 (-A.a) 0 := (hinit0 0 hy0_adm).1
      have hray00 : ∀ τ ∈ Icc (0 : ℝ) 0,
          (τ, (0 : Vec3)) ∈ A.𝒟_open ∧ patchPos4 A.Z (τ, 0) ∈ shrinkingCone4 R := by
        intro τ hτ
        have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        subst hτ0
        exact ((hbasic 0 h0_cb).1.2 0 ⟨le_rfl, le_rfl⟩)
      obtain ⟨_, hstrict00, _⟩ :=
        (A.hray_bounds h0_cb le_rfl hray00).2.2.2.2.2.2.2.2.2.2.2.1
      let e00 := hstrict00.toOpenPartialHomeomorph (patchPos4 A.Z)
      obtain ⟨ρ₀, hρ₀_pos, hball_e00⟩ :=
        Metric.isOpen_iff.mp e00.open_source (0, 0) hstrict00.mem_toOpenPartialHomeomorph_source
      -- Coordinate speed bound `‖d/dτ (patchPos4 A.Z (τ, y))‖ ≤ V_r` on `D_r`.
      let B_r : ℝ := A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)
      let V_r : ℝ := 8 * Λ ^ 2 * B_r
      have hVr_pos : 0 < V_r := by
        dsimp only [V_r, B_r]
        have h1 := Real.rpow_pos_of_pos (div_pos hR hr_pos) ((1 : ℝ) / 10000)
        have h2 := A.hC_boot
        positivity
      have hpre_near00 : ∀ p ∈ D_r,
          p.1 ≤ Λ * ((patchPos4 A.Z p) 0 + A.a) ∧
          ‖p.2 - spatialPart4 (patchPos4 A.Z p)‖ ≤ V_r * p.1 := by
        rintro ⟨s, y⟩ hp
        have hf := (hfull_iff (s, y)).mp hp.1
        have hy_cb := hf.2.1
        have hs_adm := hf.2.2.1
        have hy_adm := A.hball_Y y hy_cb
        have hp0_y := (hinit0 y hy_adm).1
        have hfr0_y := (hinit0 y hy_adm).2.1
        have hz0_pos : (state20Pos (A.Z (0, y))) 0 = -A.a := by
          change (patchPos4 A.Z (0, y)) 0 = -A.a; rw [hp0_y, mkSpacetimePt4_zero]
        have hz0_vel : state20Frame (A.Z (0, y)) 0 =
            admObserverVec4 (dev.pullbackMetric Φ) (state20Pos (A.Z (0, y))) := by
          change patchFrame4 A.Z (0, y) 0 =
            admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (0, y))
          rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
        have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W.toShrinkingVacuumEndWindow4
          A.ha_pos A.ha_le_R hf.1.le hz0_pos hz0_vel
          (fun τ hτ => (hs_adm.2 τ hτ).2)
          (fun τ hτ => (A.hZ_ode (τ, y) (hs_adm.2 τ hτ).1).hasDerivWithinAt)
        obtain ⟨hU0_p, hcomp_p, _, _⟩ :=
          patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
            A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_adm hf.1.le
            (fun τ hτ => (hs_adm.2 τ hτ).1)
        have hcont_t : ContinuousOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
          fun τ hτ => ((hcomp_p τ hτ 0).hasDerivWithinAt).continuousWithinAt
        -- Lower time-growth `s ≤ Λ * (q 0 + A.a)`:
        have hs_le : s ≤ Λ * ((patchPos4 A.Z (s, y)) 0 + A.a) := by
          let φ_l : ℝ → ℝ := fun τ => Λ * (patchPos4 A.Z (τ, y)) 0 - τ
          have hφ_c : ContinuousOn φ_l (Icc 0 s) :=
            (hcont_t.const_mul Λ).sub continuousOn_id
          have hφ_d : ∀ τ ∈ interior (Icc 0 s),
              HasDerivWithinAt φ_l (Λ * patchFrame4 A.Z (τ, y) 0 0 - 1)
                (interior (Icc 0 s)) τ := by
            intro τ hτ
            exact (((hcomp_p τ (interior_subset hτ) 0).const_mul Λ).sub
              (hasDerivAt_id τ)).hasDerivWithinAt
          have hφ_nn : ∀ τ ∈ interior (Icc 0 s),
              0 ≤ Λ * patchFrame4 A.Z (τ, y) 0 0 - 1 := by
            intro τ hτ
            have hU_ge : Λ⁻¹ ≤ patchFrame4 A.Z (τ, y) 0 0 :=
              (hb_all τ (interior_subset hτ)).2.2.2.1
            have hm := mul_le_mul_of_nonneg_left hU_ge hΛ_pos.le
            rw [mul_inv_cancel₀ hΛ_pos.ne'] at hm
            linarith only [hm]
          have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hφ_c hφ_d hφ_nn
            ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le
          dsimp only [φ_l] at hle
          rw [hp0_y, mkSpacetimePt4_zero, sub_zero] at hle
          linarith only [hle]
        -- Spatial drift `‖y - spatialPart4 (E(s, y))‖ ≤ V_r * s`:
        have hmono_t : MonotoneOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
          (strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_t fun τ hτ => by
            rw [(hcomp_p τ (interior_subset hτ) 0).deriv]
            exact hU0_p τ (interior_subset hτ)).monotoneOn
        have hcoord_bd : ∀ τ ∈ Icc 0 s, ∀ i : Fin 3,
            |patchFrame4 A.Z (τ, y) 0 (spatialIdx4 i)| ≤ (V_r / 2) := by
          intro τ hτ i
          have hsub_adm : τ ∈ patchRayAdmSet R A.𝒟_open A.Z y :=
            (hbasic y hy_cb).2.1 hτ.1 hτ.2 hs_adm
          have hrb := A.hray_bounds hy_cb hτ.1 hsub_adm.2
          have hb1 := hrb.2.2.2.1
          have hb_le := hrb.2.2.2.2.1
          have hqτ_cone := (hs_adm.2 τ hτ).2
          have hr_le_neg : r ≤ -(patchPos4 A.Z (τ, y)) 0 := by
            have h1 := hmono_t hτ ⟨hf.1.le, le_rfl⟩ hτ.2
            have h2 : (patchPos4 A.Z (s, y)) 0 < -r := hp.2
            linarith only [h1, h2]
          have hneg_pos : 0 < -(patchPos4 A.Z (τ, y)) 0 := lt_of_lt_of_le hr_pos hr_le_neg
          have hrpow_le : (R / (-(patchPos4 A.Z (τ, y)) 0)) ^ ((1 : ℝ) / 10000) ≤
              (R / r) ^ ((1 : ℝ) / 10000) :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left hR.le hr_pos hr_le_neg) (by norm_num)
          have hb_Br : - dotProduct (patchFrame4 A.Z (τ, y) 0)
              (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
                (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)))) ≤ B_r :=
            le_trans hb_le (mul_le_mul_of_nonneg_left hrpow_le (by linarith [A.hC_boot]))
          obtain ⟨_, _, _, hframe_abs⟩ :=
            orthonormal_frame_coord_bounds dev hΛ W.toShrinkingVacuumEndWindow4
              hqτ_cone (A.hZ_orth (τ, y) (hs_adm.2 τ hτ).1) (lt_of_lt_of_le zero_lt_one hb1)
          have h1 := hframe_abs 0 (spatialIdx4 i)
          have h2 : 4 * Λ ^ 2 * (- dotProduct (patchFrame4 A.Z (τ, y) 0)
              (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
                (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))))) ≤
              V_r / 2 := by
            have hm := mul_le_mul_of_nonneg_left hb_Br (by positivity : (0 : ℝ) ≤ 4 * Λ ^ 2)
            dsimp only [V_r]; linarith only [hm]
          exact le_trans h1 h2
        have hcomp_diff : ∀ i : Fin 3,
            |(patchPos4 A.Z (s, y)) (spatialIdx4 i) - y i| ≤ (V_r / 2) * s := by
          intro i
          have hyi : (patchPos4 A.Z (0, y)) (spatialIdx4 i) = y i := by
            rw [hp0_y]; simp [spatialIdx4]
          rw [← hyi]
          let c_sl := V_r / 2
          have hup : (patchPos4 A.Z (s, y)) (spatialIdx4 i) -
              (patchPos4 A.Z (0, y)) (spatialIdx4 i) ≤ c_sl * s := by
            let g_u : ℝ → ℝ := fun τ => c_sl * τ - (patchPos4 A.Z (τ, y)) (spatialIdx4 i)
            have hc_u : ContinuousOn g_u (Icc 0 s) := fun τ hτ =>
              (((hasDerivAt_id τ).const_mul c_sl).hasDerivWithinAt.sub
                ((hcomp_p τ hτ (spatialIdx4 i)).hasDerivWithinAt)).continuousWithinAt
            have hm_u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hc_u
              (fun τ hτ =>
                ((((hasDerivAt_id τ).const_mul c_sl).congr_deriv (mul_one c_sl)).sub
                  (hcomp_p τ (interior_subset hτ) (spatialIdx4 i))).hasDerivWithinAt)
              (fun τ hτ => by
                have hb := (abs_le.mp (hcoord_bd τ (interior_subset hτ) i)).2
                dsimp only [c_sl]; linarith only [hb])
              ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le
            dsimp only [g_u] at hm_u
            linarith only [hm_u]
          have hlow : -(c_sl * s) ≤ (patchPos4 A.Z (s, y)) (spatialIdx4 i) -
              (patchPos4 A.Z (0, y)) (spatialIdx4 i) := by
            let g_l : ℝ → ℝ := fun τ => c_sl * τ + (patchPos4 A.Z (τ, y)) (spatialIdx4 i)
            have hc_l : ContinuousOn g_l (Icc 0 s) := fun τ hτ =>
              (((hasDerivAt_id τ).const_mul c_sl).hasDerivWithinAt.add
                ((hcomp_p τ hτ (spatialIdx4 i)).hasDerivWithinAt)).continuousWithinAt
            have hm_l := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hc_l
              (fun τ hτ =>
                ((((hasDerivAt_id τ).const_mul c_sl).congr_deriv (mul_one c_sl)).add
                  (hcomp_p τ (interior_subset hτ) (spatialIdx4 i))).hasDerivWithinAt)
              (fun τ hτ => by
                have hb := (abs_le.mp (hcoord_bd τ (interior_subset hτ) i)).1
                dsimp only [c_sl]; linarith only [hb])
              ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le
            dsimp only [g_l] at hm_l
            linarith only [hm_l]
          exact abs_le.mpr ⟨hlow, hup⟩
        refine ⟨hs_le, ?_⟩
        have hs_pos : 0 < s := hf.1
        have hsq : ‖y - spatialPart4 (patchPos4 A.Z (s, y))‖ ^ 2 ≤ (V_r * s) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ i : Fin 3,
              ‖(y - spatialPart4 (patchPos4 A.Z (s, y))) i‖ ^ 2 ≤ ((V_r / 2) * s) ^ 2 := by
            intro i
            rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
            change |(patchPos4 A.Z (s, y)) (spatialIdx4 i) - y i| ^ 2 ≤ ((V_r / 2) * s) ^ 2
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_diff i) 2
          calc ∑ i : Fin 3, ‖(y - spatialPart4 (patchPos4 A.Z (s, y))) i‖ ^ 2
              ≤ ∑ _i : Fin 3, ((V_r / 2) * s) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
            _ = 3 * ((V_r / 2) * s) ^ 2 := by simp
            _ ≤ 4 * ((V_r / 2) * s) ^ 2 := by linarith [sq_nonneg ((V_r / 2) * s)]
            _ = (V_r * s) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (by positivity)
      -- Choose `s_* > 0` small so `q_* := patchPos4 A.Z (s_*, 0) ∈ Ω_r` has every preimage in `ball (0, 0) ρ₀`.
      have h0_ball : (0 : Vec3) ∈ Metric.ball (0 : Vec3) A.a :=
        Metric.mem_ball_self A.ha_pos
      obtain ⟨hL0_pos, _, _⟩ := hint_ball 0 h0_ball
      have hpos_cont00 : ContinuousAt (fun s => patchPos4 A.Z (s, 0)) 0 :=
        ContinuousAt.comp (g := patchPos4 A.Z) (f := fun s : ℝ => (s, (0 : Vec3)))
          (hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (A.hZ_zero 0 hy0_adm).1))
          (continuousAt_id.prodMk continuousAt_const)
      have hev_close : ∀ᶠ s in nhds (0 : ℝ),
          (patchPos4 A.Z (s, 0)) 0 < -r ∧
          Λ * ((patchPos4 A.Z (s, 0)) 0 + A.a) < ρ₀ / 2 ∧
          ‖spatialPart4 (patchPos4 A.Z (s, 0))‖ +
            V_r * (Λ * ((patchPos4 A.Z (s, 0)) 0 + A.a)) < ρ₀ / 2 := by
        have hc_t : ContinuousAt (fun s => (patchPos4 A.Z (s, 0)) 0) 0 :=
          (coordCLM4 0).continuous.continuousAt.comp hpos_cont00
        have hc_sp : ContinuousAt (fun s => ‖spatialPart4 (patchPos4 A.Z (s, 0))‖) 0 :=
          continuous_spatialPart4.norm.continuousAt.comp hpos_cont00
        have h1 : (patchPos4 A.Z (0, 0)) 0 < -r := by
          rw [hp00, mkSpacetimePt4_zero]; linarith
        have h2 : Λ * ((patchPos4 A.Z (0, 0)) 0 + A.a) < ρ₀ / 2 := by
          rw [hp00, mkSpacetimePt4_zero, neg_add_cancel, mul_zero]; exact half_pos hρ₀_pos
        have h3 : ‖spatialPart4 (patchPos4 A.Z (0, 0))‖ +
            V_r * (Λ * ((patchPos4 A.Z (0, 0)) 0 + A.a)) < ρ₀ / 2 := by
          rw [hp00, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_zero,
            neg_add_cancel, mul_zero, mul_zero, add_zero]
          exact half_pos hρ₀_pos
        exact (hc_t.eventually (isOpen_Iio.mem_nhds h1)).and
          (((hc_t.add continuousAt_const).const_mul Λ |>.eventually (isOpen_Iio.mem_nhds h2)).and
            ((hc_sp.add (((hc_t.add continuousAt_const).const_mul Λ).const_mul V_r)).eventually
              (isOpen_Iio.mem_nhds h3)))
      obtain ⟨δ₁, hδ₁_pos, hball_close⟩ := Metric.eventually_nhds_iff.mp hev_close
      let s_star : ℝ := min (patchStopTime R A.𝒟_open A.Z 0 / 2) (δ₁ / 2)
      have hs_star_pos : 0 < s_star := lt_min (half_pos hL0_pos) (half_pos hδ₁_pos)
      have hs_star_lt_L : s_star < patchStopTime R A.𝒟_open A.Z 0 :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL0_pos)
      have hs_star_dist : dist s_star 0 < δ₁ := by
        rw [dist_zero_right, Real.norm_of_nonneg hs_star_pos.le]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
      obtain ⟨hqs_lt_r, hqs_s, hqs_y⟩ := hball_close hs_star_dist
      have hp_star_Dr : (s_star, (0 : Vec3)) ∈ D_r :=
        ⟨⟨hs_star_pos, h0_ball, hs_star_lt_L⟩, hqs_lt_r⟩
      let q_star := patchPos4 A.Z (s_star, 0)
      refine ⟨q_star, hD_r_maps (s_star, 0) hp_star_Dr, ?_⟩
      rintro ⟨_, p₁, hp₁_Dr, p₂, hp₂_Dr, hne12, he₁, he₂⟩
      have hin_ball : ∀ p ∈ D_r, patchPos4 A.Z p = q_star →
          p ∈ Metric.ball ((0 : ℝ), (0 : Vec3)) ρ₀ := by
        intro p hp heq
        obtain ⟨hs_le_q, hy_le_q⟩ := hpre_near00 p hp
        rw [heq] at hs_le_q hy_le_q
        have hp1_pos : 0 < p.1 := hp.1.1
        have hy_norm : ‖p.2‖ < ρ₀ / 2 := by
          have htri : ‖p.2‖ ≤ ‖spatialPart4 q_star‖ + ‖p.2 - spatialPart4 q_star‖ := by
            have h := norm_add_le (spatialPart4 q_star) (p.2 - spatialPart4 q_star)
            rwa [add_sub_cancel] at h
          have hm : V_r * p.1 ≤ V_r * (Λ * (q_star 0 + A.a)) :=
            mul_le_mul_of_nonneg_left hs_le_q hVr_pos.le
          linarith only [htri, hy_le_q, hm, hqs_y]
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right,
          Real.norm_of_nonneg hp1_pos.le]
        exact max_lt (lt_trans (lt_of_le_of_lt hs_le_q hqs_s) (half_lt_self hρ₀_pos))
          (lt_trans hy_norm (half_lt_self hρ₀_pos))
      have hin1 := hball_e00 (hin_ball p₁ hp₁_Dr he₁)
      have hin2 := hball_e00 (hin_ball p₂ hp₂_Dr he₂)
      exact hne12 (e00.injOn hin1 hin2 (by change patchPos4 A.Z p₁ = patchPos4 A.Z p₂; rw [he₁, he₂]))
    have hM₂_empty : M₂ = ∅ := by
      by_contra hM₂_ne_empty
      obtain ⟨q_m, hq_m⟩ := Set.nonempty_iff_ne_empty.mpr hM₂_ne_empty
      obtain ⟨q_s, hq_s_Ω, hq_s_nM₂⟩ := hM₂_not_all
      have hopen_compl : IsOpen (Ω_r \ closure M₂) := hΩ_r_open.sdiff isClosed_closure
      have hcov_Ω : Ω_r ⊆ M₂ ∪ (Ω_r \ closure M₂) := by
        intro q hq
        by_cases hcl : q ∈ closure M₂
        · exact Or.inl (hM₂_rel_closed ⟨hq, hcl⟩)
        · exact Or.inr ⟨hq, hcl⟩
      have hne1 : (Ω_r ∩ M₂).Nonempty := ⟨q_m, hq_m.1, hq_m⟩
      have hne2 : (Ω_r ∩ (Ω_r \ closure M₂)).Nonempty :=
        ⟨q_s, hq_s_Ω, hq_s_Ω, fun hcl => hq_s_nM₂ (hM₂_rel_closed ⟨hq_s_Ω, hcl⟩)⟩
      rcases hΩ_r_conn.isPreconnected M₂ (Ω_r \ closure M₂)
        hM₂_open hopen_compl hcov_Ω hne1 hne2 with ⟨_, _, hqx2⟩
      exact hqx2.2.2 (subset_closure hqx2.1)
    have hinj_Dr : Set.InjOn (patchPos4 A.Z) D_r := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hmem : patchPos4 A.Z p₁ ∈ M₂ :=
        ⟨hD_r_maps p₁ hp₁, p₁, hp₁, p₂, hp₂, hne, rfl, heq.symm⟩
      rw [hM₂_empty] at hmem
      exact Set.notMem_empty _ hmem
    exact ⟨hD_r_maps, hinj_Dr, fun q hq => by
      have hq' : q ∈ Im_r := hIm_eq.symm ▸ hq
      exact hq'⟩
  -- 3. Global bijectivity `Set.BijOn (patchPos4 A.Z) 𝒟_full (fullOpenCone4 A.a)`.
  have hfull_bij : Set.BijOn (patchPos4 A.Z)
      (patchFullDomain R A.a A.𝒟_open A.Z) (fullOpenCone4 A.a) := by
    refine ⟨fun p hp => ((hfull_iff p).mp hp).2.2.2, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hq₁ : patchPos4 A.Z p₁ ∈ fullOpenCone4 A.a := ((hfull_iff p₁).mp hp₁).2.2.2
      let r : ℝ := min (-(patchPos4 A.Z p₁) 0 / 2) (A.a / 2)
      have hr_pos : 0 < r := lt_min (half_pos (neg_pos.mpr hq₁.2.1)) (half_pos A.ha_pos)
      have hra : r < A.a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self A.ha_pos)
      have hlt_r₁ : (patchPos4 A.Z p₁) 0 < -r := by
        have h1 : r ≤ -(patchPos4 A.Z p₁) 0 / 2 := min_le_left _ _
        have h2 : (patchPos4 A.Z p₁) 0 < 0 := hq₁.2.1
        linarith only [h1, h2]
      have hlt_r₂ : (patchPos4 A.Z p₂) 0 < -r := by rwa [← heq]
      exact (htrunc_bij hr_pos hra).injOn ⟨hp₁, hlt_r₁⟩ ⟨hp₂, hlt_r₂⟩ heq
    · intro q hq
      let r : ℝ := min (-q 0 / 2) (A.a / 2)
      have hr_pos : 0 < r := lt_min (half_pos (neg_pos.mpr hq.2.1)) (half_pos A.ha_pos)
      have hra : r < A.a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self A.ha_pos)
      have hq_trunc : q ∈ truncatedOpenCone4 A.a r := by
        refine ⟨hq.1, ?_, hq.2.2⟩
        have h1 : r ≤ -q 0 / 2 := min_le_left _ _
        have h2 := hq.2.1
        linarith only [h1, h2]
      obtain ⟨p, hp_trunc, rfl⟩ := (htrunc_bij hr_pos hra).surjOn hq_trunc
      exact ⟨p, hp_trunc.1, rfl⟩
  exact ⟨hproper, htrunc_bij, hfull_bij⟩


/-! ### 3A.3. Gauss Differential Identity and Uniform `(2 √Λ)`-Lipschitz Stopping Time `L(y)` -/

/-- Pure bilinear expansion of a `4 × 4` symmetric quadratic form `g` on `X = σ U + ∑_i w_i V_i`
when `Uᵀ g U = -1` and `V_iᵀ g U = 0` for all `i : Fin 3`. -/
lemma gauss_quad_bilinear4 {g : Matrix (Fin 4) (Fin 4) ℝ} (hsym : g.IsSymm)
    {U : Fin 4 → ℝ} {V : Fin 3 → Fin 4 → ℝ}
    (hUU : dotProduct U (g.mulVec U) = -1)
    (hVU : ∀ i : Fin 3, dotProduct (V i) (g.mulVec U) = 0)
    (σ : ℝ) (w : Fin 3 → ℝ) :
    let X : Fin 4 → ℝ := fun μ => σ * U μ + ∑ i : Fin 3, w i * V i μ
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => dotProduct (V i) (g.mulVec (V j))
    dotProduct X (g.mulVec U) = -σ ∧
    dotProduct X (g.mulVec X) = -σ ^ 2 + dotProduct w (H.mulVec w) := by
  intro X H
  have hsym_dp : ∀ a b : Fin 4 → ℝ, dotProduct a (g.mulVec b) = dotProduct b (g.mulVec a) := by
    intro a b
    dsimp only [dotProduct, Matrix.mulVec]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hsym.apply ν μ]
    ring
  have hUV : ∀ j : Fin 3, dotProduct U (g.mulVec (V j)) = 0 := fun j => by
    rw [hsym_dp U (V j), hVU j]
  have hX_eq : X = σ • U + (w 0 • V 0 + w 1 • V 1 + w 2 • V 2) := by
    ext μ
    simp only [X, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : dotProduct X (g.mulVec U) = -σ := by
    rw [hX_eq]
    simp only [add_dotProduct, smul_dotProduct, hUU, hVU 0, hVU 1, hVU 2,
      smul_eq_mul, mul_zero, add_zero, mul_neg, mul_one]
  have hmulX : g.mulVec X =
      σ • g.mulVec U + (w 0 • g.mulVec (V 0) + w 1 • g.mulVec (V 1) + w 2 • g.mulVec (V 2)) := by
    rw [hX_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  have h2 : dotProduct X (g.mulVec X) = -σ ^ 2 + dotProduct w (H.mulVec w) := by
    rw [hmulX, hX_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hUU, hVU 0, hVU 1, hVU 2, hUV 0, hUV 1, hUV 2, smul_eq_mul, mul_zero, zero_add, add_zero]
    dsimp only [H, dotProduct, Matrix.mulVec]
    simp only [Matrix.of_apply, Fin.sum_univ_three]
    ring
  exact ⟨h1, h2⟩

/-- **Differential of `patchPos4` and Gauss Quadratic Form Identity on `A.𝒟_open`**:
At every `p ∈ A.𝒟_open`:
1. `HasStrictFDerivAt (patchPos4 A.Z) (fderiv ℝ (patchPos4 A.Z) p) p`;
2. `(fderiv ℝ (patchPos4 A.Z) p (σ, w)) μ = σ * patchFrame4 A.Z p 0 μ + ∑ i, w i * patchVarVec4 A.Z p i μ`;
3. `(fderiv ℝ (patchPos4 A.Z) p (σ, w))ᵀ g4 U = -σ`;
4. `(fderiv ℝ (patchPos4 A.Z) p (σ, w))ᵀ g4 (fderiv ℝ (patchPos4 A.Z) p (σ, w)) =
    -σ² + wᵀ (patchSyncMetric3 g4 A.Z p) w`. -/
lemma patchPos4_fderiv_and_gauss_quad {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ}
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W)
    {p : ℝ × Vec3} (hp : p ∈ A.𝒟_open) :
    let g4 := dev.pullbackMetric Φ
    let q := patchPos4 A.Z p
    let L_p := fderiv ℝ (patchPos4 A.Z) p
    HasStrictFDerivAt (patchPos4 A.Z) L_p p ∧
    (∀ (σ : ℝ) (w : Vec3) (μ : Fin 4),
      (L_p (σ, w)) μ =
        σ * patchFrame4 A.Z p 0 μ + ∑ i : Fin 3, w i * patchVarVec4 A.Z p i μ) ∧
    (∀ (σ : ℝ) (w : Vec3),
      dotProduct (fun μ => (L_p (σ, w)) μ) ((g4 q).mulVec (patchFrame4 A.Z p 0)) = -σ) ∧
    (∀ (σ : ℝ) (w : Vec3),
      dotProduct (fun μ => (L_p (σ, w)) μ) ((g4 q).mulVec (fun μ => (L_p (σ, w)) μ)) =
        -σ ^ 2 + dotProduct (fun i => w i) ((patchSyncMetric3 g4 A.Z p).mulVec (fun i => w i))) := by
  intro g4 q L_p
  obtain ⟨_, _, hvac, _, _, _, _⟩ := windowAdmOpen4_props dev W
  have hZ_adm : ∀ r ∈ A.𝒟_open, state20Pos (A.Z r) ∈ windowAdmOpen4 W :=
    fun r hr => (A.hZ_star r hr).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, _⟩ :=
    patch_smoothness_and_initial dev W A.a A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨_, _, hvar_orth_U, _, _, _, _⟩ :=
    patch_gauss_and_jacobi_ode dev W A.a A.h𝒟_open A.hZ_cd A.hZ_zero A.hZ_star A.hZ_ode A.hZ_orth
  have hstrict : HasStrictFDerivAt (patchPos4 A.Z) L_p p := by
    have hcd1 : ContDiffAt ℝ 1 (patchPos4 A.Z) p :=
      (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds hp)).of_le (by simp)
    exact hcd1.hasStrictFDerivAt (by norm_num)
  have hcurve_s : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Vec3)) p.1 := by
    have hc := ((ContinuousLinearMap.inl ℝ ℝ Vec3).hasFDerivAt (x := p.1)).hasDerivAt
    have hconst : HasDerivAt (fun _ : ℝ => ((0 : ℝ), p.2)) ((0 : ℝ), (0 : Vec3)) p.1 :=
      hasDerivAt_const p.1 ((0 : ℝ), p.2)
    have hsum := hc.add hconst
    simp only [Pi.add_def, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at hsum
    exact hsum
  have happly : ∀ (σ : ℝ) (w : Vec3) (μ : Fin 4),
      (L_p (σ, w)) μ =
        σ * patchFrame4 A.Z p 0 μ + ∑ i : Fin 3, w i * patchVarVec4 A.Z p i μ := by
    intro σ w μ
    have hsplit : (σ, w) =
        σ • ((1 : ℝ), (0 : Vec3)) + ∑ i : Fin 3, (w i) • ((0 : ℝ), basisVec3 i) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply PiLp.ext
        intro j
        rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, piLp_sum_apply,
          Finset.sum_eq_single j]
        · simp [PiLp.smul_apply]
        · intro i _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsplit, map_add, map_smul, map_sum]
    simp only [map_smul]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
    have h10 : (L_p (1, 0)) μ = patchFrame4 A.Z p 0 μ := by
      have hd : HasDerivAt (fun τ => patchPos4 A.Z (τ, p.2)) (L_p (1, 0)) p.1 :=
        show HasDerivAt ((patchPos4 A.Z) ∘ fun τ : ℝ => (τ, p.2)) _ p.1 from
          hstrict.hasFDerivAt.comp_hasDerivAt p.1 hcurve_s
      have hd_μ := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt p.1 hd
      have hpos_s_μ : HasDerivAt (fun τ => (patchPos4 A.Z (τ, p.2)) μ)
          (patchFrame4 A.Z p 0 μ) p.1 := by
        have hd_z := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt p.1
          (A.hZ_ode p hp)
        have hval : ((coordCLM4 μ).comp state20Pos) (geodesicFrameSpray20 g4 (A.Z p)) =
            patchFrame4 A.Z p 0 μ := by
          change (state20Pos (geodesicFrameSpray20 g4 (A.Z p))) μ = patchFrame4 A.Z p 0 μ
          dsimp [geodesicFrameSpray20, patchFrame4]
          rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
          · simp [PiLp.smul_apply]
          · intro ν _ hne; simp [PiLp.smul_apply, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ μ)).elim
        rwa [hval] at hd_z
      exact hd_μ.unique hpos_s_μ
    rw [h10]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hvi := (contDiffOn_spatial_fderiv3_top A.h𝒟_open
      ((coordCLM4 μ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 p hp
    have h2 := DFunLike.congr_fun
      (((coordCLM4 μ).hasFDerivAt.comp p hstrict.hasFDerivAt).fderiv) (0, basisVec3 i)
    dsimp only [patchVarVec4]
    exact (hvi.trans h2).symm
  have hsym_q : (g4 q).IsSymm := hvac.lorentzian.symm q (hZ_adm p hp)
  have hUU : dotProduct (patchFrame4 A.Z p 0) ((g4 q).mulVec (patchFrame4 A.Z p 0)) = -1 := by
    have h0 := A.hZ_orth p hp 0 0
    dsimp only [patchFrame4, q, patchPos4]
    simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
  have hVU : ∀ i : Fin 3,
      dotProduct (patchVarVec4 A.Z p i) ((g4 q).mulVec (patchFrame4 A.Z p 0)) = 0 :=
    fun i => hvar_orth_U p hp i
  refine ⟨hstrict, happly, fun σ w => ?_, fun σ w => ?_⟩
  · have hfn : (fun μ => (L_p (σ, w)) μ) =
        fun μ => σ * patchFrame4 A.Z p 0 μ + ∑ i : Fin 3, w i * patchVarVec4 A.Z p i μ := by
      ext μ; exact happly σ w μ
    rw [hfn]
    exact (gauss_quad_bilinear4 hsym_q hUU hVU σ (fun i => w i)).1
  · have hfn : (fun μ => (L_p (σ, w)) μ) =
        fun μ => σ * patchFrame4 A.Z p 0 μ + ∑ i : Fin 3, w i * patchVarVec4 A.Z p i μ := by
      ext μ; exact happly σ w μ
    rw [hfn]
    exact (gauss_quad_bilinear4 hsym_q hUU hVU σ (fun i => w i)).2

/-- Sequential strip-limit continuation lemma: if a sequence `u : ℕ → ℝ × Vec3` in `𝒟_full`
with `(patchPos4 A.Z (u n)) 0 ≤ -r` (`0 < r ≤ A.a`) converges to `p_lim` with `0 < p_lim.1` and
`p_lim.2 ∈ closedBall 0 A.a`, then the entire ray `[0, p_lim.1] × {p_lim.2}` lies in `A.𝒟_open`
and `shrinkingCone4 R` with `(patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r`. -/
lemma patchRay_strip_limit_of_tendsto {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ A.a)
    {u : ℕ → ℝ × Vec3} {p_lim : ℝ × Vec3}
    (hu_full : ∀ n : ℕ, u n ∈ patchFullDomain R A.a A.𝒟_open A.Z)
    (hu_r : ∀ n : ℕ, (patchPos4 A.Z (u n)) 0 ≤ -r)
    (hu_tend : Filter.Tendsto u Filter.atTop (nhds p_lim))
    (hs_pos : 0 < p_lim.1)
    (hy_cb : p_lim.2 ∈ Metric.closedBall (0 : Vec3) A.a) :
    (∀ τ ∈ Icc 0 p_lim.1,
      (τ, p_lim.2) ∈ A.𝒟_open ∧
      patchPos4 A.Z (τ, p_lim.2) ∈ shrinkingCone4 R ∧
      (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r) ∧
    p_lim.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p_lim.2 := by
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨_, _, _, hfull_iff, _, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  have hut1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p_lim.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_tend
  have hut2 : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds p_lim.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_tend
  let A_set : Set ℝ :=
    {σ ∈ Icc 0 p_lim.1 | ∀ τ ∈ Icc 0 σ,
      (τ, p_lim.2) ∈ A.𝒟_open ∧
      patchPos4 A.Z (τ, p_lim.2) ∈ shrinkingCone4 R ∧
      (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r}
  have h0_A : (0 : ℝ) ∈ A_set := by
    have hy_adm := A.hball_Y p_lim.2 hy_cb
    have hp0 := (hinit0 p_lim.2 hy_adm).1
    refine ⟨⟨le_rfl, hs_pos.le⟩, fun τ hτ => ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    refine ⟨(A.hZ_zero p_lim.2 hy_adm).1, ?_, ?_⟩
    · rw [hp0]
      exact ⟨by simp; linarith [A.ha_le_R], by simp; linarith [A.ha_pos],
        by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_cb⟩
    · rw [hp0, mkSpacetimePt4_zero]; linarith
  have hbdd_A : BddAbove A_set := ⟨p_lim.1, fun _ hσ => hσ.1.2⟩
  let σ_star : ℝ := sSup A_set
  have hσ_ge0 : 0 ≤ σ_star := le_csSup hbdd_A h0_A
  have hσ_le : σ_star ≤ p_lim.1 := csSup_le ⟨0, h0_A⟩ fun _ hσ => hσ.1.2
  have hσ_in_A : σ_star ∈ A_set := by
    by_cases hσ0 : σ_star = 0
    · rwa [hσ0]
    · have hσ_pos : 0 < σ_star := lt_of_le_of_ne hσ_ge0 (Ne.symm hσ0)
      have hIco : ∀ τ ∈ Ico 0 σ_star,
          (τ, p_lim.2) ∈ A.𝒟_open ∧
          state20Pos (A.Z (τ, p_lim.2)) ∈ shrinkingCone4 R ∧
          (state20Pos (A.Z (τ, p_lim.2))) 0 ≤ -r := by
        intro τ hτ
        obtain ⟨σ, hσ_A, hτ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_A⟩ hτ.2
        exact hσ_A.2 τ ⟨hτ.1, hτ_lt.le⟩
      have hend := A.hZ_cont_strip hy_cb hr_pos hr_le hσ_pos hIco
      refine ⟨⟨hσ_ge0, hσ_le⟩, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = σ_star
      · subst hτ_eq; exact hend
      · exact hIco τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩
  have hσ_eq : σ_star = p_lim.1 := by
    refine le_antisymm hσ_le ?_
    by_contra hlt_lim
    have hlt' : σ_star < p_lim.1 := lt_of_not_ge hlt_lim
    obtain ⟨δ, hδ_pos, hball_D⟩ :=
      Metric.isOpen_iff.mp A.h𝒟_open (σ_star, p_lim.2)
        (hσ_in_A.2 σ_star ⟨hσ_ge0, le_rfl⟩).1
    let η : ℝ := min (δ / 2) ((p_lim.1 - σ_star) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt'))
    have hη_in_A : σ_star + η ∈ A_set := by
      refine ⟨⟨by linarith,
        by dsimp only [η]; linarith [min_le_right (δ / 2) ((p_lim.1 - σ_star) / 2)]⟩,
        fun τ hτ => ?_⟩
      by_cases hτσ : τ ≤ σ_star
      · exact hσ_in_A.2 τ ⟨hτ.1, hτσ⟩
      · have hgt : σ_star < τ := lt_of_not_ge hτσ
        have hτ_lt_lim : τ < p_lim.1 := by
          have h1 : η ≤ (p_lim.1 - σ_star) / 2 := min_le_right _ _
          linarith [hτ.2, h1]
        have hτ_in_D : (τ, p_lim.2) ∈ A.𝒟_open := by
          refine hball_D ?_
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hgt.le), dist_self]
          have h1 : η ≤ δ / 2 := min_le_left _ _
          exact max_lt (by linarith [hτ.2, h1, half_lt_self hδ_pos]) hδ_pos
        have hev_n : ∀ᶠ n in Filter.atTop,
            τ < (u n).1 ∧ (τ, (u n).2) ∈ A.𝒟_open := by
          filter_upwards [(tendsto_order.mp hut1).1 τ hτ_lt_lim,
            hut2.eventually (Metric.ball_mem_nhds p_lim.2 (half_pos hδ_pos))] with n hn_s hn_y
          refine ⟨hn_s, hball_D ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hgt.le)]
          have h1 : η ≤ δ / 2 := min_le_left _ _
          exact max_lt (by linarith [hτ.2, h1, half_lt_self hδ_pos])
            (lt_trans (Metric.mem_ball.mp hn_y) (half_lt_self hδ_pos))
        have hpos_cont : ContinuousAt (patchPos4 A.Z) (τ, p_lim.2) :=
          hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hτ_in_D)
        have htend_q : Filter.Tendsto (fun n => patchPos4 A.Z (τ, (u n).2))
            Filter.atTop (nhds (patchPos4 A.Z (τ, p_lim.2))) :=
          hpos_cont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hut2)
        have hev_strip : ∀ᶠ n in Filter.atTop,
            -R ≤ (patchPos4 A.Z (τ, (u n).2)) 0 ∧
            (patchPos4 A.Z (τ, (u n).2)) 0 ≤ -r ∧
            ‖spatialPart4 (patchPos4 A.Z (τ, (u n).2))‖ ≤ -(patchPos4 A.Z (τ, (u n).2)) 0 := by
          filter_upwards [hev_n] with n ⟨hn_s, _⟩
          have huf := (hfull_iff (u n)).mp (hu_full n)
          have hc := huf.2.2.1.2 τ ⟨hτ.1, hn_s.le⟩
          obtain ⟨hU0_n, hcomp_n, _, _⟩ :=
            patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
              A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y _ huf.2.1) huf.1.le
              (fun r' hr' => (huf.2.2.1.2 r' hr').1)
          have hcont_n : ContinuousOn (fun r' => (patchPos4 A.Z (r', (u n).2)) 0)
              (Icc 0 (u n).1) :=
            fun r' hr' => ((hcomp_n r' hr' 0).hasDerivWithinAt).continuousWithinAt
          have hmono_n := (strictMonoOn_of_deriv_pos (convex_Icc 0 (u n).1) hcont_n
            fun r' hr' => by
              rw [(hcomp_n r' (interior_subset hr') 0).deriv]
              exact hU0_n r' (interior_subset hr')).monotoneOn
          have hle_un : (patchPos4 A.Z (τ, (u n).2)) 0 ≤ (patchPos4 A.Z (u n)) 0 :=
            hmono_n ⟨hτ.1, hn_s.le⟩ ⟨huf.1.le, le_rfl⟩ hn_s.le
          exact ⟨hc.2.1, le_trans hle_un (hu_r n), hc.2.2.2⟩
        have ht0_tend := (coordCLM4 0).continuous.continuousAt.tendsto.comp htend_q
        have hsp_tend := continuous_spatialPart4.norm.continuousAt.tendsto.comp htend_q
        have hge_R : -R ≤ (patchPos4 A.Z (τ, p_lim.2)) 0 :=
          ge_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.1)
        have hle_r : (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r :=
          le_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.2.1)
        have hsp_le : ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ ≤
            -(patchPos4 A.Z (τ, p_lim.2)) 0 := by
          have hdiff_nn : 0 ≤ -(patchPos4 A.Z (τ, p_lim.2)) 0 -
              ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ :=
            ge_of_tendsto (ht0_tend.neg.sub hsp_tend)
              (hev_strip.mono fun _ h => sub_nonneg.mpr h.2.2)
          linarith only [hdiff_nn]
        exact ⟨hτ_in_D, ⟨hge_R, lt_of_le_of_lt hle_r (by linarith), hsp_le⟩, hle_r⟩
    have hle_sup := le_csSup hbdd_A hη_in_A
    linarith only [hle_sup, hη_pos]
  rw [hσ_eq] at hσ_in_A
  exact ⟨hσ_in_A.2, ⟨hs_pos.le, fun τ hτ => ⟨(hσ_in_A.2 τ hτ).1, (hσ_in_A.2 τ hτ).2.1⟩⟩⟩

/-- **Uniform `(2 * Real.sqrt Λ)`-Lipschitz Continuity of `patchStopTime` on `closedBall 0 A.a`**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`Λ ≥ 2`) with anchor `A`, the geodesic stopping time
`L(y) = patchStopTime R A.𝒟_open A.Z y` satisfies
`|L y₁ - L y₂| ≤ 2 * Real.sqrt Λ * ‖y₁ - y₂‖` for all `y₁, y₂ ∈ Metric.closedBall (0 : Vec3) A.a`,
and in particular is continuous on `Metric.closedBall (0 : Vec3) A.a`. -/
theorem patchStopTime_lipschitzOn {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    let L := patchStopTime R A.𝒟_open A.Z
    (∀ y₁ ∈ Metric.closedBall (0 : Vec3) A.a,
      ∀ y₂ ∈ Metric.closedBall (0 : Vec3) A.a,
        |L y₁ - L y₂| ≤ 2 * Real.sqrt Λ * ‖y₁ - y₂‖) ∧
    ContinuousOn L (Metric.closedBall (0 : Vec3) A.a) := by
  intro L
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hsqrtΛ_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hbasic, hrim, _, hfull_iff, ⟨_, hfull_open, _⟩, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  -- One-sided Lipschitz bound `L y₁ - L y₂ ≤ 2 * √Λ * ‖y₂ - y₁‖`.
  have hone_side : ∀ {y₁ y₂ : Vec3},
      y₁ ∈ Metric.closedBall (0 : Vec3) A.a →
      y₂ ∈ Metric.closedBall (0 : Vec3) A.a →
      L y₁ - L y₂ ≤ 2 * Real.sqrt Λ * ‖y₂ - y₁‖ := by
    intro y₁ y₂ hy₁ hy₂
    by_cases hv_zero : y₂ - y₁ = 0
    · have hy_eq : y₂ = y₁ := sub_eq_zero.mp hv_zero
      subst hy_eq; simp
    · let v : Vec3 := y₂ - y₁
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_zero
      have hv_sq_eq : ∑ i : Fin 3, (v i) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      -- Core shooting step for `(2 * √Λ + ε) * ‖v‖ < s₁' < L y₁`.
      have hshoot : ∀ {ε s₁' : ℝ}, 0 < ε →
          (2 * Real.sqrt Λ + ε) * ‖v‖ < s₁' → s₁' < L y₁ →
          s₁' - (2 * Real.sqrt Λ + ε) * ‖v‖ ≤ L y₂ := by
        intro ε s₁' hε_pos hc_lt_s₁ hs₁'_lt
        let c_sl : ℝ := (2 * Real.sqrt Λ + ε) * ‖v‖
        have hc_sl_pos : 0 < c_sl := by dsimp only [c_sl]; positivity
        let σ_min : ℝ := s₁' - c_sl
        have hσ_min_pos : 0 < σ_min := sub_pos.mpr hc_lt_s₁
        let γ : ℝ → ℝ × Vec3 := fun θ => (s₁' - θ * c_sl, y₁ + θ • v)
        have hγ_cont : Continuous γ :=
          (continuous_const.sub (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.smul continuous_const))
        have hγ_d : ∀ θ : ℝ, HasDerivAt γ (-c_sl, v) θ := by
          intro θ
          have hd1 : HasDerivAt (fun ξ : ℝ => s₁' - ξ * c_sl) (-c_sl) θ :=
            (((hasDerivAt_id' θ).mul_const c_sl).const_sub s₁').congr_deriv (by ring)
          have hd2 : HasDerivAt (fun ξ : ℝ => y₁ + ξ • v) v θ :=
            (((hasDerivAt_id' θ).smul_const v).const_add y₁).congr_deriv (by simp)
          exact hd1.prodMk hd2
        have hγ_props : ∀ θ ∈ Icc (0 : ℝ) 1,
            σ_min ≤ (γ θ).1 ∧ (γ θ).2 ∈ Metric.closedBall (0 : Vec3) A.a := by
          intro θ hθ
          refine ⟨?_, ?_⟩
          · dsimp only [γ, σ_min]
            have hm : θ * c_sl ≤ 1 * c_sl := mul_le_mul_of_nonneg_right hθ.2 hc_sl_pos.le
            linarith only [hm]
          · have hconv : (γ θ).2 = (1 - θ) • y₁ + θ • y₂ := by
              dsimp only [γ, v]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
            rw [hconv]
            exact (convex_closedBall (0 : Vec3) A.a) hy₁ hy₂
              (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
        -- `γ 0 = (s₁', y₁) ∈ 𝒟_full`.
        have hγ0_full : γ 0 ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
          have hs₁'_pos : 0 < s₁' := lt_trans hc_sl_pos hc_lt_s₁
          have hL₁_pos : 0 < L y₁ := lt_trans hs₁'_pos hs₁'_lt
          have hy₁_ball : y₁ ∈ Metric.ball (0 : Vec3) A.a := by
            rw [Metric.mem_ball, dist_zero_right]
            have hle : ‖y₁‖ ≤ A.a := by simpa [Metric.mem_closedBall] using hy₁
            refine lt_of_le_of_ne hle fun hnorm => ?_
            linarith [hrim y₁ hnorm, hL₁_pos]
          dsimp only [γ]
          simp only [ zero_mul, sub_zero, zero_smul, add_zero]
          exact ⟨hs₁'_pos, hy₁_ball, hs₁'_lt⟩
        let r₀ : ℝ := -(patchPos4 A.Z (γ 0)) 0
        have hr₀_bounds : 0 < r₀ ∧ r₀ < A.a := by
          have hq0 := ((hfull_iff (γ 0)).mp hγ0_full).2.2.2
          dsimp only [r₀]
          exact ⟨neg_pos.mpr hq0.2.1, by linarith only [hq0.1]⟩
        -- Pointwise past-timelike derivative lemma for `W_vec p := fderiv (patchPos4 A.Z) p (-c_sl, v)`.
        have hW_past : ∀ p : ℝ × Vec3,
            0 < p.1 → p.2 ∈ Metric.closedBall (0 : Vec3) A.a →
            p.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p.2 →
            let W_p : Fin 4 → ℝ := fun μ => (fderiv ℝ (patchPos4 A.Z) p (-c_sl, v)) μ
            (∀ θ : ℝ, γ θ = p →
              ∀ μ : Fin 4, HasDerivAt (fun ξ => (patchPos4 A.Z (γ ξ)) μ) (W_p μ) θ) ∧
            dotProduct W_p (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec W_p) < 0 ∧
            W_p 0 < 0 := by
          intro p hp1_pos hp2_cb hp_adm W_p
          have hp_D : p ∈ A.𝒟_open := (hp_adm.2 p.1 ⟨hp1_pos.le, le_rfl⟩).1
          have hq_cone : patchPos4 A.Z p ∈ shrinkingCone4 R :=
            (hp_adm.2 p.1 ⟨hp1_pos.le, le_rfl⟩).2
          obtain ⟨hstrict_p, happly_p, _, hquad_p⟩ :=
            patchPos4_fderiv_and_gauss_quad dev W.toShrinkingVacuumEndWindow4 A hp_D
          have hchain : ∀ θ : ℝ, γ θ = p →
              ∀ μ : Fin 4, HasDerivAt (fun ξ => (patchPos4 A.Z (γ ξ)) μ) (W_p μ) θ := by
            intro θ hγθ μ
            have hd_E : HasDerivAt (fun ξ => patchPos4 A.Z (γ ξ))
                (fderiv ℝ (patchPos4 A.Z) p (-c_sl, v)) θ := by
              have h1 : HasFDerivAt (patchPos4 A.Z) (fderiv ℝ (patchPos4 A.Z) p) (γ θ) :=
                hγθ.symm ▸ hstrict_p.hasFDerivAt
              exact show HasDerivAt ((patchPos4 A.Z) ∘ γ) _ θ from
                h1.comp_hasDerivAt θ (hγ_d θ)
            exact (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt θ hd_E
          have hsync_le : dotProduct (fun i => v i)
              ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec (fun i => v i)) ≤
              4 * Λ * ‖v‖ ^ 2 := by
            have hb := ((A.hray_bounds hp2_cb hp1_pos.le hp_adm.2).2.2.2.2.2.1 (fun i => v i)).2
            rwa [hv_sq_eq] at hb
          have hc_sq_gt : 4 * Λ * ‖v‖ ^ 2 < c_sl ^ 2 := by
            have h1 : 4 * Λ < (2 * Real.sqrt Λ + ε) ^ 2 := by
              have hsq : (Real.sqrt Λ) ^ 2 = Λ := Real.sq_sqrt hΛ_pos.le
              nlinarith only [hsq, hsqrtΛ_pos, hε_pos]
            have hm := mul_lt_mul_of_pos_right h1 (pow_pos hv_pos 2)
            dsimp only [c_sl]
            linarith [show ((2 * Real.sqrt Λ + ε) * ‖v‖) ^ 2 =
              (2 * Real.sqrt Λ + ε) ^ 2 * ‖v‖ ^ 2 by ring]
          have hW_timelike :
              dotProduct W_p (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec W_p) < 0 := by
            have hq := hquad_p (-c_sl) v
            rw [neg_sq] at hq
            dsimp only [W_p]
            linarith only [hq, hsync_le, hc_sq_gt]
          -- Show `W_p 0 < 0` via the 1-parameter timelike homotopy `Y α = c_sl U - α ∑ v_i V_i`.
          have hW0_neg : W_p 0 < 0 := by
            obtain ⟨_, _, hvac, _, _, _, _⟩ := windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
            obtain ⟨_, _, hvar_orth_U, _, _, _, _⟩ :=
              patch_gauss_and_jacobi_ode dev W.toShrinkingVacuumEndWindow4 A.a
                A.h𝒟_open A.hZ_cd A.hZ_zero A.hZ_star A.hZ_ode A.hZ_orth
            have hsym_q : ((dev.pullbackMetric Φ) (patchPos4 A.Z p)).IsSymm :=
              hvac.lorentzian.symm _ (hZ_adm p hp_D)
            have hUU : dotProduct (patchFrame4 A.Z p 0)
                (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec (patchFrame4 A.Z p 0)) = -1 := by
              have h0 := A.hZ_orth p hp_D 0 0
              dsimp only [patchFrame4, patchPos4]
              simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
            have hU0_pos : 0 < patchFrame4 A.Z p 0 0 :=
              (patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
                A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y p.2 hp2_cb) hp1_pos.le
                (fun τ hτ => (hp_adm.2 τ hτ).1)).1 p.1 ⟨hp1_pos.le, le_rfl⟩
            have hY0_ne : ∀ α ∈ Icc (0 : ℝ) 1,
                c_sl * patchFrame4 A.Z p 0 0 +
                  ∑ i : Fin 3, (-α * v i) * patchVarVec4 A.Z p i 0 ≠ 0 := by
              intro α hα
              let Y_α : Fin 4 → ℝ := fun μ =>
                c_sl * patchFrame4 A.Z p 0 μ +
                  ∑ i : Fin 3, (-α * v i) * patchVarVec4 A.Z p i μ
              have hY_quad : dotProduct Y_α
                  (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec Y_α) < 0 := by
                have hq_α : dotProduct Y_α
                    (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec Y_α) =
                    -c_sl ^ 2 + dotProduct (fun i => -α * v i)
                      ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec
                        (fun i => -α * v i)) :=
                  (gauss_quad_bilinear4 hsym_q hUU
                    (fun i => hvar_orth_U p hp_D i) c_sl (fun i => -α * v i)).2
                have hscale : dotProduct (fun i => -α * v i)
                    ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec (fun i => -α * v i)) =
                    α ^ 2 * dotProduct (fun i => v i)
                      ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec (fun i => v i)) := by
                  dsimp only [dotProduct, Matrix.mulVec]
                  simp only [Fin.sum_univ_three]
                  ring
                have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith only [hα.1, hα.2]
                have hsync_nn : 0 ≤ dotProduct (fun i => v i)
                    ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec (fun i => v i)) :=
                  le_trans (by positivity)
                    ((A.hray_bounds hp2_cb hp1_pos.le hp_adm.2).2.2.2.2.2.1 (fun i => v i)).1
                have hle_α : α ^ 2 * dotProduct (fun i => v i)
                    ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z p).mulVec (fun i => v i)) ≤
                    4 * Λ * ‖v‖ ^ 2 :=
                  le_trans (mul_le_of_le_one_left hsync_nn hα_sq_le) hsync_le
                linarith only [hq_α, hscale, hle_α, hc_sq_gt]
              have hY_ne : Y_α ≠ 0 := by
                intro hzero; rw [hzero] at hY_quad
                simp only [Matrix.mulVec_zero, dotProduct_zero, lt_self_iff_false] at hY_quad
              exact causal_vec_zero_ne_zero_of_spatial_posDef
                (W.spatial_posDef (patchPos4 A.Z p) hq_cone) hY_ne hY_quad.le
            let a₀ : ℝ := c_sl * patchFrame4 A.Z p 0 0
            let b₀ : ℝ := ∑ i : Fin 3, v i * patchVarVec4 A.Z p i 0
            have ha₀_pos : 0 < a₀ := mul_pos hc_sl_pos hU0_pos
            have hW0_eq : W_p 0 = -(a₀ - b₀) := by
              have h := happly_p (-c_sl) v 0
              dsimp only [W_p, a₀, b₀]
              linarith only [h]
            have hab_pos : 0 < a₀ - b₀ := by
              by_contra hnot
              have hle : a₀ ≤ b₀ := by linarith only [hnot]
              have hb₀_pos : 0 < b₀ := lt_of_lt_of_le ha₀_pos hle
              let α₀ : ℝ := a₀ / b₀
              have hα₀_mem : α₀ ∈ Icc (0 : ℝ) 1 :=
                ⟨(div_pos ha₀_pos hb₀_pos).le, (div_le_one hb₀_pos).mpr hle⟩
              have hne := hY0_ne α₀ hα₀_mem
              have heq0 : c_sl * patchFrame4 A.Z p 0 0 +
                  ∑ i : Fin 3, (-α₀ * v i) * patchVarVec4 A.Z p i 0 = 0 := by
                have hsum_α : ∑ i : Fin 3, (-α₀ * v i) * patchVarVec4 A.Z p i 0 = -α₀ * b₀ := by
                  dsimp only [b₀]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
                rw [hsum_α]
                dsimp only [α₀]
                have hcancel : - (a₀ / b₀) * b₀ = -a₀ := by
                  rw [neg_mul, div_mul_cancel₀ _ hb₀_pos.ne']
                rw [hcancel]
                dsimp only [a₀]; ring
              exact hne heq0
            rw [hW0_eq]; linarith only [hab_pos]
          exact ⟨hchain, hW_timelike, hW0_neg⟩
        -- Connected continuation along `θ ∈ [0, 1]`.
        let Θ_adm : Set ℝ :=
          {θ ∈ Icc (0 : ℝ) 1 | ∀ ζ ∈ Icc 0 θ, γ ζ ∈ patchFullDomain R A.a A.𝒟_open A.Z}
        have h0_Θ : (0 : ℝ) ∈ Θ_adm := by
          refine ⟨⟨le_rfl, zero_le_one⟩, fun ζ hζ => ?_⟩
          have hζ0 : ζ = 0 := le_antisymm hζ.2 hζ.1
          subst hζ0; exact hγ0_full
        have hbdd_Θ : BddAbove Θ_adm := ⟨1, fun _ hθ => hθ.1.2⟩
        let θ_star : ℝ := sSup Θ_adm
        have hθ_le1 : θ_star ≤ 1 := csSup_le ⟨0, h0_Θ⟩ fun _ hθ => hθ.1.2
        -- Openness of `𝒟_full` at `γ 0` forces `0 < θ_star`.
        have hθ_pos : 0 < θ_star := by
          have hev : ∀ᶠ ζ in nhds (0 : ℝ), γ ζ ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
            hγ_cont.continuousAt.eventually (hfull_open.mem_nhds hγ0_full)
          obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.eventually_nhds_iff.mp hev
          let η₀ : ℝ := min (1 / 2) (δ₀ / 2)
          have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (half_pos hδ₀_pos)
          have hη₀_Θ : η₀ ∈ Θ_adm := by
            refine ⟨⟨hη₀_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩, fun ζ hζ => hball₀ ?_⟩
            rw [dist_zero_right, Real.norm_of_nonneg hζ.1]
            exact lt_of_le_of_lt (le_trans hζ.2 (min_le_right _ _)) (half_lt_self hδ₀_pos)
          exact lt_of_lt_of_le hη₀_pos (le_csSup hbdd_Θ hη₀_Θ)
        have hIco_full : ∀ ζ ∈ Ico 0 θ_star, γ ζ ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
          intro ζ hζ
          obtain ⟨θ, hθ_Θ, hζ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_Θ⟩ hζ.2
          exact hθ_Θ.2 ζ ⟨hζ.1, hζ_lt.le⟩
        -- `(patchPos4 A.Z (γ ζ)) 0 ≤ -r₀` for all `ζ ∈ [0, θ_star)`.
        have hIco_le_r₀ : ∀ ζ ∈ Ico 0 θ_star, (patchPos4 A.Z (γ ζ)) 0 ≤ -r₀ := by
          intro ζ hζ
          have hanti : AntitoneOn (fun ξ => (patchPos4 A.Z (γ ξ)) 0) (Icc 0 ζ) := by
            have hd_neg : ∀ ξ ∈ Icc 0 ζ,
                ∃ w₀ < 0, HasDerivAt (fun ξ' => (patchPos4 A.Z (γ ξ')) 0) w₀ ξ := by
              intro ξ hξ
              have hξ_Ico : ξ ∈ Ico 0 θ_star := ⟨hξ.1, lt_of_le_of_lt hξ.2 hζ.2⟩
              have hf_ξ := (hfull_iff (γ ξ)).mp (hIco_full ξ hξ_Ico)
              obtain ⟨hch, _, hw0_neg⟩ := hW_past (γ ξ) hf_ξ.1 hf_ξ.2.1 hf_ξ.2.2.1
              exact ⟨_, hw0_neg, hch ξ rfl 0⟩
            have hc_t : ContinuousOn (fun ξ => (patchPos4 A.Z (γ ξ)) 0) (Icc 0 ζ) := by
              intro ξ hξ
              obtain ⟨_, _, hd⟩ := hd_neg ξ hξ
              exact hd.hasDerivWithinAt.continuousWithinAt
            exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 ζ) hc_t
              (fun ξ hξ => by
                have hc := interior_subset hξ
                have hf_ξ := (hfull_iff (γ ξ)).mp
                  (hIco_full ξ ⟨hc.1, lt_of_le_of_lt hc.2 hζ.2⟩)
                exact ((hW_past (γ ξ) hf_ξ.1 hf_ξ.2.1 hf_ξ.2.2.1).1 ξ rfl 0).hasDerivWithinAt)
              (fun ξ hξ => by
                have hc := interior_subset hξ
                have hf_ξ := (hfull_iff (γ ξ)).mp
                  (hIco_full ξ ⟨hc.1, lt_of_le_of_lt hc.2 hζ.2⟩)
                exact (hW_past (γ ξ) hf_ξ.1 hf_ξ.2.1 hf_ξ.2.2.1).2.2.le)
          have hle := hanti ⟨le_rfl, hζ.1⟩ ⟨hζ.1, le_rfl⟩ hζ.1
          dsimp only [r₀]; linarith only [hle]
        -- Strip-limit continuation to `θ_star`:
        let ζ_seq : ℕ → ℝ := fun n => θ_star * (1 - 1 / ((n : ℝ) + 2))
        have hζ_Ico : ∀ n : ℕ, ζ_seq n ∈ Ico 0 θ_star := by
          intro n
          have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden_pos).mpr (by linarith)
          have hpos1 : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden_pos
          refine ⟨mul_nonneg hθ_pos.le (by linarith), ?_⟩
          nlinarith only [hθ_pos, hpos1]
        have hζ_tend : Filter.Tendsto ζ_seq Filter.atTop (nhds θ_star) := by
          have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2))
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul θ_star
          simpa only [sub_zero, mul_one] using h1
        have hγ_star_mem : θ_star ∈ Icc (0 : ℝ) 1 := ⟨hθ_pos.le, hθ_le1⟩
        have hγ_star_props := hγ_props θ_star hγ_star_mem
        obtain ⟨hray_star, hadm_star⟩ :=
          patchRay_strip_limit_of_tendsto dev hΛ W A hr₀_bounds.1 hr₀_bounds.2.le
            (u := fun n => γ (ζ_seq n)) (p_lim := γ θ_star)
            (fun n => hIco_full _ (hζ_Ico n))
            (fun n => hIco_le_r₀ _ (hζ_Ico n))
            (hγ_cont.continuousAt.tendsto.comp hζ_tend)
            (lt_of_lt_of_le hσ_min_pos hγ_star_props.1)
            hγ_star_props.2
        -- Show `γ θ_star ∈ 𝒟_full` by ruling out lateral boundary contact at `θ_star`.
        have hγ_star_full : γ θ_star ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
          have hs_star_pos : 0 < (γ θ_star).1 := lt_of_lt_of_le hσ_min_pos hγ_star_props.1
          have hend := hray_star (γ θ_star).1 ⟨hs_star_pos.le, le_rfl⟩
          have hgt_a : -A.a < (patchPos4 A.Z (γ θ_star)) 0 :=
            (patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
              A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y _ hγ_star_props.2) hs_star_pos.le
              (fun τ hτ => (hadm_star.2 τ hτ).1)).2.2.2 (γ θ_star).1 ⟨hs_star_pos, le_rfl⟩
          have hsp_lt : ‖spatialPart4 (patchPos4 A.Z (γ θ_star))‖ <
              -(patchPos4 A.Z (γ θ_star)) 0 := by
            refine lt_of_le_of_ne hend.2.1.2.2 fun hlat => ?_
            obtain ⟨hch_star, hW_time_star, hW0_neg_star⟩ :=
              hW_past (γ θ_star) hs_star_pos hγ_star_props.2 hadm_star
            let negW : Fin 4 → ℝ := fun μ => - (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) μ
            have hnegW_causal : dotProduct negW
                (((dev.pullbackMetric Φ) (patchPos4 A.Z (γ θ_star))).mulVec negW) ≤ 0 := by
              have heq_neg : dotProduct negW
                  (((dev.pullbackMetric Φ) (patchPos4 A.Z (γ θ_star))).mulVec negW) =
                  dotProduct (fun μ => (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) μ)
                    (((dev.pullbackMetric Φ) (patchPos4 A.Z (γ θ_star))).mulVec
                      (fun μ => (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) μ)) := by
                dsimp only [negW]
                change dotProduct (-(fun μ => (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) μ))
                  (((dev.pullbackMetric Φ) (patchPos4 A.Z (γ θ_star))).mulVec
                    (-(fun μ => (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) μ))) = _
                rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
              rw [heq_neg]; exact hW_time_star.le
            have hnegW0_pos : 0 < negW 0 := by dsimp only [negW]; linarith only [hW0_neg_star]
            obtain ⟨hsp_ne, hd_negW_pos⟩ :=
              strict_lateral_outflow_of_zero_pos dev W hend.2.1 hlat hnegW_causal hnegW0_pos
            let f_lat : ℝ → ℝ := fun ξ =>
              (patchPos4 A.Z (γ ξ)) 0 + ‖spatialPart4 (patchPos4 A.Z (γ ξ))‖
            let d_star : ℝ :=
              (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) 0 +
                ∑ i : Fin 3,
                  (spatialPart4 (patchPos4 A.Z (γ θ_star)) i /
                    ‖spatialPart4 (patchPos4 A.Z (γ θ_star))‖) *
                    (fderiv ℝ (patchPos4 A.Z) (γ θ_star) (-c_sl, v)) (spatialIdx4 i)
            have hf_d : HasDerivAt f_lat d_star θ_star :=
              hasDerivAt_lateral_func4 (hch_star θ_star rfl) hsp_ne
            have hd_star_neg : d_star < 0 := by
              have hsum_neg : d_star = -(negW 0 +
                  ∑ i : Fin 3,
                    (spatialPart4 (patchPos4 A.Z (γ θ_star)) i /
                      ‖spatialPart4 (patchPos4 A.Z (γ θ_star))‖) *
                      negW (spatialIdx4 i)) := by
                dsimp only [d_star, negW]
                simp only [Fin.sum_univ_three]
                ring
              linarith only [hsum_neg, hd_negW_pos]
            have hf_star0 : f_lat θ_star = 0 := by dsimp only [f_lat]; linarith only [hlat]
            have htend_sl := (hasDerivAt_iff_tendsto_slope.mp hf_d).mono_left
              (nhdsWithin_mono θ_star (fun ξ (h : ξ ∈ Iio θ_star) => ne_of_lt h))
            have hev_nonneg : ∀ᶠ ξ in 𝓝[<] θ_star, 0 ≤ slope f_lat θ_star ξ := by
              filter_upwards [Ioo_mem_nhdsLT hθ_pos] with ξ hξ
              have hq_ξ := ((hfull_iff (γ ξ)).mp (hIco_full ξ ⟨hξ.1.le, hξ.2⟩)).2.2.2
              have hf_ξ_neg : f_lat ξ < 0 := by dsimp only [f_lat]; linarith only [hq_ξ.2.2]
              rw [slope_def_field, hf_star0, sub_zero]
              exact div_nonneg_of_nonpos hf_ξ_neg.le (sub_neg.mpr hξ.2).le
            have hd_ge0 : 0 ≤ d_star := ge_of_tendsto htend_sl hev_nonneg
            linarith only [hd_star_neg, hd_ge0]
          exact (hfull_iff (γ θ_star)).mpr
            ⟨hs_star_pos, hγ_star_props.2, hadm_star,
              ⟨hgt_a, lt_of_le_of_lt hend.2.2 (by linarith [hr₀_bounds.1]), hsp_lt⟩⟩
        have hθ_in_Θ : θ_star ∈ Θ_adm := by
          refine ⟨hγ_star_mem, fun ζ hζ => ?_⟩
          by_cases hζ_eq : ζ = θ_star
          · subst hζ_eq; exact hγ_star_full
          · exact hIco_full ζ ⟨hζ.1, lt_of_le_of_ne hζ.2 hζ_eq⟩
        have hθ_eq1 : θ_star = 1 := by
          refine le_antisymm hθ_le1 ?_
          by_contra hlt1
          have hlt1' : θ_star < 1 := lt_of_not_ge hlt1
          have hev : ∀ᶠ ζ in nhds θ_star, γ ζ ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
            hγ_cont.continuousAt.eventually (hfull_open.mem_nhds hγ_star_full)
          obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.eventually_nhds_iff.mp hev
          let η₁ : ℝ := min ((1 - θ_star) / 2) (δ₁ / 2)
          have hη₁_pos : 0 < η₁ := lt_min (half_pos (sub_pos.mpr hlt1')) (half_pos hδ₁_pos)
          have hplus_Θ : θ_star + η₁ ∈ Θ_adm := by
            refine ⟨⟨by linarith,
              by dsimp only [η₁]; linarith [min_le_left ((1 - θ_star) / 2) (δ₁ / 2)]⟩,
              fun ζ hζ => ?_⟩
            by_cases hζ_le : ζ ≤ θ_star
            · exact hθ_in_Θ.2 ζ ⟨hζ.1, hζ_le⟩
            · have hgt : θ_star < ζ := lt_of_not_ge hζ_le
              refine hball₁ ?_
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
              have h1 : η₁ ≤ δ₁ / 2 := min_le_right _ _
              linarith [hζ.2, h1, half_lt_self hδ₁_pos]
          have hle_sup := le_csSup hbdd_Θ hplus_Θ
          linarith only [hle_sup, hη₁_pos]
        have hγ1_full : γ 1 ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
          rw [← hθ_eq1]; exact hγ_star_full
        have hlt_L₂ : (γ 1).1 < L (γ 1).2 := hγ1_full.2.2
        have hγ1_fst : (γ 1).1 = s₁' - (2 * Real.sqrt Λ + ε) * ‖v‖ := by
          dsimp only [γ, c_sl]; ring
        have hγ1_snd : (γ 1).2 = y₂ := by
          dsimp only [γ, v]; rw [one_smul, add_sub_cancel]
        rw [hγ1_fst, hγ1_snd] at hlt_L₂
        exact hlt_L₂.le
      -- Pass to the limit `s₁' ↑ L y₁` and `ε ↓ 0`.
      by_cases hL₁_le : L y₁ ≤ 2 * Real.sqrt Λ * ‖v‖
      · have hL₂_nn : 0 ≤ L y₂ := (hbasic y₂ hy₂).2.2.2.1
        linarith only [hL₁_le, hL₂_nn]
      · have hgt : 2 * Real.sqrt Λ * ‖v‖ < L y₁ := lt_of_not_ge hL₁_le
        refine le_of_forall_pos_le_add fun η hη_pos => ?_
        let δ : ℝ := min (η / 2) ((L y₁ - 2 * Real.sqrt Λ * ‖v‖) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (half_pos (sub_pos.mpr hgt))
        let s₁' : ℝ := L y₁ - δ / 2
        let ε : ℝ := δ / (2 * ‖v‖)
        have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
        have hεv : ε * ‖v‖ = δ / 2 := by
          dsimp only [ε]
          have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
          field_simp [hv_ne]
        have hc_lt_s₁ : (2 * Real.sqrt Λ + ε) * ‖v‖ < s₁' := by
          have h1 : (2 * Real.sqrt Λ + ε) * ‖v‖ = 2 * Real.sqrt Λ * ‖v‖ + ε * ‖v‖ := by ring
          have h2 : δ ≤ (L y₁ - 2 * Real.sqrt Λ * ‖v‖) / 2 := min_le_right _ _
          dsimp only [s₁']
          linarith only [h1, hεv, h2, hδ_pos]
        have hs₁'_lt : s₁' < L y₁ := by dsimp only [s₁']; linarith only [hδ_pos]
        have hle_L₂ := hshoot hε_pos hc_lt_s₁ hs₁'_lt
        have hδ_le_η : δ ≤ η / 2 := min_le_left _ _
        have hexp : s₁' - (2 * Real.sqrt Λ + ε) * ‖v‖ =
            L y₁ - 2 * Real.sqrt Λ * ‖v‖ - δ := by
          dsimp only [s₁']
          have h1 : (2 * Real.sqrt Λ + ε) * ‖v‖ = 2 * Real.sqrt Λ * ‖v‖ + ε * ‖v‖ := by ring
          linarith only [h1, hεv]
        linarith only [hle_L₂, hexp, hδ_le_η, hη_pos]
  have hlip : ∀ y₁ ∈ Metric.closedBall (0 : Vec3) A.a,
      ∀ y₂ ∈ Metric.closedBall (0 : Vec3) A.a,
        |L y₁ - L y₂| ≤ 2 * Real.sqrt Λ * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    have h1 := hone_side hy₁ hy₂
    have h2 := hone_side hy₂ hy₁
    rw [norm_sub_rev y₂ y₁] at h1
    rw [abs_sub_le_iff]
    exact ⟨h1, h2⟩
  have hcont : ContinuousOn L (Metric.closedBall (0 : Vec3) A.a) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε_pos
    let δ : ℝ := ε / (2 * Real.sqrt Λ + 1)
    have hden_pos : 0 < 2 * Real.sqrt Λ + 1 := by positivity
    refine ⟨δ, div_pos hε_pos hden_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hdist
    calc |L y - L y₀|
        ≤ 2 * Real.sqrt Λ * ‖y - y₀‖ := hlip y hy y₀ hy₀
      _ ≤ (2 * Real.sqrt Λ + 1) * ‖y - y₀‖ := by nlinarith [norm_nonneg (y - y₀)]
      _ < (2 * Real.sqrt Λ + 1) * δ := mul_lt_mul_of_pos_left hdist hden_pos
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  exact ⟨hlip, hcont⟩


/-! ## Section 3B. Global `C^∞` Inverse `E⁻¹`, Unique Interior Tip `(s_*, y_*)`, and `C^∞` Strictly Spacelike Lateral Exit -/

/-! ### 3B.1. Global `C^∞` Inverse `patchGlobalInv4` on `fullOpenCone4` and `(DE)⁻¹` Bounds -/

/-- Global inverse `(patchPos4 Z)⁻¹ : fullOpenCone4 a → patchFullDomain R a 𝒟_open Z` defined via
`Function.invFunOn`. -/
def patchGlobalInv4 (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20) :
    SpacetimePt4 → ℝ × Vec3 :=
  Function.invFunOn (patchPos4 Z) (patchFullDomain R a 𝒟_open Z)

/-- **Global `C^∞` Diffeomorphism Inverse `patchGlobalInv4` and `(DE)⁻¹` Derivative Bounds**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`) with anchor `A`,
`E_inv := patchGlobalInv4 R A.a A.𝒟_open A.Z` satisfies:
1. `Set.BijOn E_inv (fullOpenCone4 A.a) (patchFullDomain R A.a A.𝒟_open A.Z)`,
   `E_inv (patchPos4 A.Z p) = p` on `patchFullDomain`, and `patchPos4 A.Z (E_inv q) = q` on
   `fullOpenCone4 A.a`;
2. `ContDiffOn ℝ ⊤ E_inv (fullOpenCone4 A.a)`;
3. at every `q ∈ fullOpenCone4 A.a` and `X : SpacetimePt4`,
   `(fderiv ℝ E_inv q X).1 = - Xᵀ (g4 q) (U(E_inv q))` and
   `‖fderiv ℝ E_inv q X‖ ≤ 7 * Λ² * A.C_boot * (R / (-q 0))^(1 / 10000) * ‖X‖`. -/
theorem patchGlobalInv4_smooth_and_fderiv_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    let E_inv := patchGlobalInv4 R A.a A.𝒟_open A.Z
    let 𝒟_full := patchFullDomain R A.a A.𝒟_open A.Z
    Set.BijOn E_inv (fullOpenCone4 A.a) 𝒟_full ∧
    (∀ p ∈ 𝒟_full, E_inv (patchPos4 A.Z p) = p) ∧
    (∀ q ∈ fullOpenCone4 A.a, patchPos4 A.Z (E_inv q) = q) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) E_inv (fullOpenCone4 A.a) ∧
    (∀ q ∈ fullOpenCone4 A.a, ∀ X : SpacetimePt4,
      (fderiv ℝ E_inv q X).1 =
        - dotProduct (fun μ => X μ)
            (((dev.pullbackMetric Φ) q).mulVec (patchFrame4 A.Z (E_inv q) 0)) ∧
      ‖fderiv ℝ E_inv q X‖ ≤
        7 * Λ ^ 2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) * ‖X‖) := by
  intro E_inv 𝒟_full
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, _⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨_, _, _, hfull_iff, ⟨hfull_sub, hfull_open, _⟩, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨_, _, hfull_bij⟩ := patchPos4_proper_and_global_bijOn dev hR hΛ W A
  have hleft_inv : ∀ p ∈ 𝒟_full, E_inv (patchPos4 A.Z p) = p := by
    intro p hp
    have hex : ∃ p' ∈ 𝒟_full, patchPos4 A.Z p' = patchPos4 A.Z p := ⟨p, hp, rfl⟩
    have hpos := Function.invFunOn_pos hex
    exact hfull_bij.injOn hpos.1 hp hpos.2
  have hmaps_inv : Set.MapsTo E_inv (fullOpenCone4 A.a) 𝒟_full := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hfull_bij.surjOn hq
    rwa [hleft_inv p hp]
  have hright_inv : ∀ q ∈ fullOpenCone4 A.a, patchPos4 A.Z (E_inv q) = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hfull_bij.surjOn hq
    rw [hleft_inv p hp]
  have hbij_inv : Set.BijOn E_inv (fullOpenCone4 A.a) 𝒟_full := by
    refine ⟨hmaps_inv, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [← hright_inv q₁ hq₁, ← hright_inv q₂ hq₂, heq]
    · intro p hp
      exact ⟨patchPos4 A.Z p, hfull_bij.mapsTo hp, hleft_inv p hp⟩
  -- Local identification with `localInverse` at every `q ∈ fullOpenCone4 A.a`.
  have hloc_smooth_and_deriv : ∀ q ∈ fullOpenCone4 A.a,
      ContDiffAt ℝ (⊤ : ℕ∞) E_inv q ∧
      ∀ X : SpacetimePt4,
        (fderiv ℝ E_inv q X).1 =
          - dotProduct (fun μ => X μ)
              (((dev.pullbackMetric Φ) q).mulVec (patchFrame4 A.Z (E_inv q) 0)) ∧
        ‖fderiv ℝ E_inv q X‖ ≤
          7 * Λ ^ 2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) * ‖X‖ := by
    intro q hq
    let p := E_inv q
    have hp_full : p ∈ 𝒟_full := hmaps_inv hq
    have hEp : patchPos4 A.Z p = q := hright_inv q hq
    have hf := (hfull_iff p).mp hp_full
    have hrb := A.hray_bounds hf.2.1 hf.1.le hf.2.2.1.2
    have hb_le : - dotProduct (patchFrame4 A.Z p 0)
          (((dev.pullbackMetric Φ) (patchPos4 A.Z p)).mulVec
            (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z p))) ≤
        A.C_boot * (R / (-(patchPos4 A.Z p) 0)) ^ ((1 : ℝ) / 10000) := hrb.2.2.2.2.1
    obtain ⟨DE_equiv, hstrict, hsymm_bd⟩ := hrb.2.2.2.2.2.2.2.2.2.2.2.1
    let e0 := hstrict.toOpenPartialHomeomorph (patchPos4 A.Z)
    let e_loc := e0.restrOpen 𝒟_full hfull_open
    have hp_src : p ∈ e_loc.source :=
      ⟨hstrict.mem_toOpenPartialHomeomorph_source, hp_full⟩
    have hq_tgt : q ∈ e_loc.target := by
      rw [← hEp]; exact e_loc.map_source hp_src
    let W_q : Set SpacetimePt4 := e_loc.target ∩ fullOpenCone4 A.a
    have hW_open : IsOpen W_q := e_loc.open_target.inter (isOpen_fullOpenCone4 A.a)
    have hq_W : q ∈ W_q := ⟨hq_tgt, hq⟩
    have hev_eq : E_inv =ᶠ[nhds q] hstrict.localInverse (patchPos4 A.Z) DE_equiv p := by
      filter_upwards [hW_open.mem_nhds hq_W] with q' hq'
      have hm := e_loc.map_target hq'.1
      have h1 : E_inv q' ∈ 𝒟_full := hmaps_inv hq'.2
      have h2 : e_loc.symm q' ∈ 𝒟_full := hm.2
      have heq_E : patchPos4 A.Z (E_inv q') = patchPos4 A.Z (e_loc.symm q') := by
        rw [hright_inv q' hq'.2]
        exact (e_loc.right_inv hq'.1).symm
      exact hfull_bij.injOn h1 h2 heq_E
    have hcd_p : ContDiffAt ℝ (⊤ : ℕ∞) (patchPos4 A.Z) p :=
      hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds (hfull_sub hp_full))
    have hcd_loc : ContDiffAt ℝ (⊤ : ℕ∞)
        (hcd_p.localInverse hstrict.hasFDerivAt (by simp)) (patchPos4 A.Z p) :=
      hcd_p.to_localInverse hstrict.hasFDerivAt (by simp)
    rw [hEp] at hcd_loc
    have hcd_q : ContDiffAt ℝ (⊤ : ℕ∞) E_inv q :=
      hcd_loc.congr_of_eventuallyEq hev_eq
    have hfd_loc : HasFDerivAt (hstrict.localInverse (patchPos4 A.Z) DE_equiv p)
        (DE_equiv.symm : SpacetimePt4 →L[ℝ] (ℝ × Vec3)) (patchPos4 A.Z p) :=
      hstrict.to_localInverse.hasFDerivAt
    rw [hEp] at hfd_loc
    have hfd_q : HasFDerivAt E_inv (DE_equiv.symm : SpacetimePt4 →L[ℝ] (ℝ × Vec3)) q :=
      hfd_loc.congr_of_eventuallyEq hev_eq
    have hfderiv_eq : fderiv ℝ E_inv q = (DE_equiv.symm : SpacetimePt4 →L[ℝ] (ℝ × Vec3)) :=
      hfd_q.fderiv
    refine ⟨hcd_q, fun X => ?_⟩
    rw [hfderiv_eq]
    change (DE_equiv.symm X).1 = _ ∧ ‖DE_equiv.symm X‖ ≤ _
    obtain ⟨hfst, hnorm_le⟩ := hsymm_bd X
    rw [hEp] at hfst hnorm_le hb_le
    refine ⟨hfst, le_trans hnorm_le ?_⟩
    have hm : 7 * Λ ^ 2 * (- dotProduct (patchFrame4 A.Z p 0)
        (((dev.pullbackMetric Φ) q).mulVec (admObserverVec4 (dev.pullbackMetric Φ) q))) * ‖X‖ ≤
        7 * Λ ^ 2 * (A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)) * ‖X‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb_le (by positivity))
        (norm_nonneg X)
    linarith only [hm]
  have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞) E_inv (fullOpenCone4 A.a) :=
    fun q hq => (hloc_smooth_and_deriv q hq).1.contDiffWithinAt
  exact ⟨hbij_inv, hleft_inv, hright_inv, hcd_on,
    fun q hq X => (hloc_smooth_and_deriv q hq).2 X⟩

/-! ### 3B.2. Slice Shrinkage, Central Reparametrization, and Unique Interior Tip `(s_*, y_*)` -/

lemma mkSpacetimePt4_reconstruct (q : SpacetimePt4) :
    mkSpacetimePt4 (q 0) (spatialPart4 q) = q := by
  apply PiLp.ext
  intro μ
  fin_cases μ <;> rfl

lemma mkSpacetimePt4_linear_decomp (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x = t • basisE4 0 + mkSpacetimePt4 0 x := by
  apply PiLp.ext
  intro μ
  fin_cases μ <;>
    simp [mkSpacetimePt4, basisE4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma mkSpacetimePt4_zero_smul (θ : ℝ) (x : Vec3) :
    mkSpacetimePt4 0 (θ • x) = θ • mkSpacetimePt4 0 x := by
  apply PiLp.ext
  intro μ
  fin_cases μ <;>
    simp [mkSpacetimePt4, PiLp.smul_apply, smul_eq_mul]

lemma norm_basisE4_zero : ‖basisE4 0‖ = 1 := by
  have hsq : ‖basisE4 0‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [basisE4]
  exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one)
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

/-- **Unique Interior Tip `(s_*, y_*)`, Uniform `O((-t)^(9999 / 10000))` Tip Convergence of `E_inv`,
and Lateral-Exit Classification of `ball 0 A.a \ {y_*}`**:
On any `StrictlyOutflowingWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`) with anchor `A`, there exists a
unique interior label `y_* ∈ Metric.ball (0 : Vec3) A.a` (`‖y_*‖ < A.a`) such that, setting
`s_* := patchStopTime R A.𝒟_open A.Z y_*`:
1. `0 < s_*`;
2. for every `q ∈ fullOpenCone4 A.a`,
   `‖patchGlobalInv4 R A.a A.𝒟_open A.Z q - (s_*, y_*)‖ ≤
     15 * Λ ^ 2 * A.C_boot * R ^ (1 / 10000) * (-q 0) ^ (9999 / 10000)`;
3. `Filter.Tendsto (fun s => patchPos4 A.Z (s, y_*)) (𝓝[<] s_*) (nhds 0)`;
4. `y_*` is the unique tip ray in `ball 0 A.a`: every `y ∈ Metric.ball (0 : Vec3) A.a` with
   `y ≠ y_*` exits through the lateral boundary before `t = 0`:
   `(L y, y) ∈ A.𝒟_open ∧ patchPos4 A.Z (L y, y) ∈ shrinkingCone4 R ∧
    ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ = -(patchPos4 A.Z (L y, y)) 0`. -/
theorem patchGlobalInv4_unique_interior_tip {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    let L := patchStopTime R A.𝒟_open A.Z
    let E_inv := patchGlobalInv4 R A.a A.𝒟_open A.Z
    ∃ y_tip ∈ Metric.ball (0 : Vec3) A.a,
      0 < L y_tip ∧
      (∀ q ∈ fullOpenCone4 A.a,
        ‖E_inv q - (L y_tip, y_tip)‖ ≤
          15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000) * (-q 0) ^ ((9999 : ℝ) / 10000)) ∧
      Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip)) (𝓝[<] (L y_tip)) (nhds 0) ∧
      (∀ y ∈ Metric.ball (0 : Vec3) A.a,
        Filter.Tendsto (fun s => patchPos4 A.Z (s, y)) (𝓝[<] (L y)) (nhds 0) → y = y_tip) ∧
      (∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
        (L y, y) ∈ A.𝒟_open ∧
        patchPos4 A.Z (L y, y) ∈ shrinkingCone4 R ∧
        ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ = -(patchPos4 A.Z (L y, y)) 0) := by
  intro L E_inv
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hC_pos : 0 < A.C_boot := lt_of_lt_of_le zero_lt_one A.hC_boot
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hbasic, hrim, hint_ball, hfull_iff, ⟨hfull_sub, _, _⟩, hdichot⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨_, hL_cont⟩ := patchStopTime_lipschitzOn dev hΛ W A
  obtain ⟨hbij_inv, hleft_inv, hright_inv, hEinv_cd, hEinv_bd⟩ :=
    patchGlobalInv4_smooth_and_fderiv_bounds dev hR hΛ W A
  let K₀ : ℝ := 7 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)
  have hK₀_pos : 0 < K₀ := by
    dsimp only [K₀]
    have h1 := Real.rpow_pos_of_pos hR ((1 : ℝ) / 10000)
    positivity
  -- 1. Slice diameter shrinkage: `‖E_inv q - E_inv (mkSpacetimePt4 (q 0) 0)‖ ≤ K₀ * (-q 0)^(9999/10000)`.
  have hslice_shrink : ∀ q ∈ fullOpenCone4 A.a,
      ‖E_inv q - E_inv (mkSpacetimePt4 (q 0) 0)‖ ≤
        K₀ * (-q 0) ^ ((9999 : ℝ) / 10000) := by
    intro q hq
    let t := q 0
    let x := spatialPart4 q
    have ht_gt : -A.a < t := hq.1
    have ht_lt : t < 0 := hq.2.1
    have hneg_pos : 0 < -t := neg_pos.mpr ht_lt
    have hx_lt : ‖x‖ < -t := hq.2.2
    let σ : ℝ → SpacetimePt4 := fun θ => mkSpacetimePt4 t (θ • x)
    have hσ_mem : ∀ θ ∈ Icc (0 : ℝ) 1, σ θ ∈ fullOpenCone4 A.a := by
      intro θ hθ
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [σ]; rw [mkSpacetimePt4_zero]; exact ht_gt
      · dsimp only [σ]; rw [mkSpacetimePt4_zero]; exact ht_lt
      · dsimp only [σ]
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_smul,
          Real.norm_of_nonneg hθ.1]
        calc θ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg x)
          _ = ‖x‖ := one_mul _
          _ < -t := hx_lt
    have hσ_d : ∀ θ : ℝ, HasDerivAt σ (mkSpacetimePt4 0 x) θ := by
      intro θ
      have hfn : σ = fun ξ : ℝ => t • basisE4 0 + ξ • mkSpacetimePt4 0 x := by
        funext ξ
        dsimp only [σ]
        rw [mkSpacetimePt4_linear_decomp, mkSpacetimePt4_zero_smul]
      rw [hfn]
      exact (((hasDerivAt_id' θ).smul_const (mkSpacetimePt4 0 x)).const_add
        (t • basisE4 0)).congr_deriv (by simp)
    have hcomp_d : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun ξ => E_inv (σ ξ))
          (fderiv ℝ E_inv (σ θ) (mkSpacetimePt4 0 x)) (Icc 0 1) θ := by
      intro θ hθ
      have hcd1 : ContDiffAt ℝ 1 E_inv (σ θ) :=
        ((hEinv_cd.contDiffAt ((isOpen_fullOpenCone4 A.a).mem_nhds (hσ_mem θ hθ))).of_le (by simp))
      have hfd := hcd1.differentiableAt (by norm_num) |>.hasFDerivAt
      exact (show HasDerivAt (E_inv ∘ σ) _ θ from
        hfd.comp_hasDerivAt θ (hσ_d θ)).hasDerivWithinAt
    have hcomp_bd : ∀ θ ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ E_inv (σ θ) (mkSpacetimePt4 0 x)‖ ≤
          K₀ * (-t) ^ ((9999 : ℝ) / 10000) := by
      intro θ hθ
      have hbd := (hEinv_bd (σ θ) (hσ_mem θ hθ) (mkSpacetimePt4 0 x)).2
      have hσ0 : (σ θ) 0 = t := by dsimp only [σ]; rw [mkSpacetimePt4_zero]
      rw [hσ0, norm_mkSpacetimePt4_zero] at hbd
      have hdiv_rpow : (R / (-t)) ^ ((1 : ℝ) / 10000) =
          R ^ ((1 : ℝ) / 10000) * (-t) ^ (-(1 : ℝ) / 10000) := by
        rw [div_eq_mul_inv, Real.mul_rpow hR.le (inv_nonneg.mpr hneg_pos.le),
          Real.inv_rpow hneg_pos.le, ← Real.rpow_neg hneg_pos.le]
        ring_nf
      have hrpow_mul : (-t) ^ (-(1 : ℝ) / 10000) * (-t) =
          (-t) ^ ((9999 : ℝ) / 10000) := by
        calc (-t) ^ (-(1 : ℝ) / 10000) * (-t)
            = (-t) ^ (-(1 : ℝ) / 10000) * (-t) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (-t) ^ ((9999 : ℝ) / 10000) := by
              rw [← Real.rpow_add hneg_pos]; norm_num
      have hx_le : 7 * Λ ^ 2 * A.C_boot * (R / (-t)) ^ ((1 : ℝ) / 10000) * ‖x‖ ≤
          7 * Λ ^ 2 * A.C_boot * (R / (-t)) ^ ((1 : ℝ) / 10000) * (-t) :=
        mul_le_mul_of_nonneg_left hx_lt.le (by
          have := Real.rpow_pos_of_pos (div_pos hR hneg_pos) ((1 : ℝ) / 10000)
          positivity)
      calc ‖fderiv ℝ E_inv (σ θ) (mkSpacetimePt4 0 x)‖
          ≤ 7 * Λ ^ 2 * A.C_boot * (R / (-t)) ^ ((1 : ℝ) / 10000) * (-t) :=
            le_trans hbd hx_le
        _ = K₀ * ((-t) ^ (-(1 : ℝ) / 10000) * (-t)) := by
            dsimp only [K₀]; rw [hdiv_rpow]; ring
        _ = K₀ * (-t) ^ ((9999 : ℝ) / 10000) := by rw [hrpow_mul]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hcomp_d hcomp_bd (convex_Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hσ1 : σ 1 = q := by
      dsimp only [σ, t, x]; rw [one_smul, mkSpacetimePt4_reconstruct]
    have hσ0_pt : σ 0 = mkSpacetimePt4 (q 0) 0 := by
      dsimp only [σ, t]; rw [zero_smul]
    rw [hσ1, hσ0_pt] at hmvt
    simpa only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hmvt
  -- 2. Central axis reparametrization `u = (-t)^(9999 / 10000) ∈ (0, u₀)`.
  let u₀ : ℝ := A.a ^ ((9999 : ℝ) / 10000)
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos A.ha_pos _
  let q_c : ℝ → SpacetimePt4 := fun u => mkSpacetimePt4 (-(u ^ ((10000 : ℝ) / 9999))) 0
  have hqc_mem : ∀ u ∈ Ioo 0 u₀, q_c u ∈ fullOpenCone4 A.a := by
    intro u hu
    have hu_pow_pos : 0 < u ^ ((10000 : ℝ) / 9999) := Real.rpow_pos_of_pos hu.1 _
    have hu_pow_lt : u ^ ((10000 : ℝ) / 9999) < A.a := by
      calc u ^ ((10000 : ℝ) / 9999)
          < u₀ ^ ((10000 : ℝ) / 9999) :=
            Real.rpow_lt_rpow hu.1.le hu.2 (by norm_num)
        _ = A.a := by
            dsimp only [u₀]
            rw [← Real.rpow_mul A.ha_pos.le]
            norm_num
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [q_c]; rw [mkSpacetimePt4_zero]; linarith
    · dsimp only [q_c]; rw [mkSpacetimePt4_zero]; linarith
    · dsimp only [q_c]; rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_zero]
      linarith
  let M_c : ℝ := ((10000 : ℝ) / 9999) * K₀
  have hMc_pos : 0 < M_c := by dsimp only [M_c]; positivity
  have hcentral_lip : ∀ u₁ ∈ Ioo 0 u₀, ∀ u₂ ∈ Ioo 0 u₀,
      ‖E_inv (q_c u₂) - E_inv (q_c u₁)‖ ≤ M_c * ‖u₂ - u₁‖ := by
    intro u₁ hu₁ u₂ hu₂
    let a_l := min u₁ u₂
    let b_r := max u₁ u₂
    have ha_pos : 0 < a_l := lt_min hu₁.1 hu₂.1
    have hb_lt : b_r < u₀ := max_lt hu₁.2 hu₂.2
    have hsub_Ioo : Icc a_l b_r ⊆ Ioo 0 u₀ :=
      fun u hu => ⟨lt_of_lt_of_le ha_pos hu.1, lt_of_le_of_lt hu.2 hb_lt⟩
    have hqc_d : ∀ u ∈ Icc a_l b_r,
        HasDerivWithinAt (fun ξ => E_inv (q_c ξ))
          (fderiv ℝ E_inv (q_c u)
            ((-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) • basisE4 0))
          (Icc a_l b_r) u := by
      intro u hu
      have hu_Ioo := hsub_Ioo hu
      have hrpow_d : HasDerivAt (fun ξ : ℝ => -(ξ ^ ((10000 : ℝ) / 9999)))
          (-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) u := by
        have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := (10000 : ℝ) / 9999)
          (Or.inl hu_Ioo.1.ne')).neg
        exact h1.congr_deriv (by norm_num)
      have hq_fn : q_c = fun ξ : ℝ => (-(ξ ^ ((10000 : ℝ) / 9999))) • basisE4 0 := by
        funext ξ
        dsimp only [q_c]
        rw [mkSpacetimePt4_linear_decomp]
        have h00 : mkSpacetimePt4 0 0 = 0 := by
          apply PiLp.ext; intro μ; fin_cases μ <;> simp [mkSpacetimePt4]
        rw [h00, add_zero]
      have hqd_u : HasDerivAt q_c
          ((-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) • basisE4 0) u := by
        rw [hq_fn]; exact hrpow_d.smul_const (basisE4 0)
      have hcd1 : ContDiffAt ℝ 1 E_inv (q_c u) :=
        (hEinv_cd.contDiffAt ((isOpen_fullOpenCone4 A.a).mem_nhds (hqc_mem u hu_Ioo))).of_le
          (by simp)
      exact (show HasDerivAt (E_inv ∘ q_c) _ u from
        (hcd1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u hqd_u).hasDerivWithinAt
    have hqc_bd : ∀ u ∈ Icc a_l b_r,
        ‖fderiv ℝ E_inv (q_c u)
          ((-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) • basisE4 0)‖ ≤ M_c := by
      intro u hu
      have hu_Ioo := hsub_Ioo hu
      have hu_pos : 0 < u := hu_Ioo.1
      have hbd := (hEinv_bd (q_c u) (hqc_mem u hu_Ioo)
        ((-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) • basisE4 0)).2
      have hqc0 : -((q_c u) 0) = u ^ ((10000 : ℝ) / 9999) := by
        dsimp only [q_c]; rw [mkSpacetimePt4_zero, neg_neg]
      rw [hqc0] at hbd
      have hvel_norm : ‖(-(((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) • basisE4 0‖ =
          ((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999) := by
        have hpos_v : 0 < ((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999) := by
          have := Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 9999)
          positivity
        rw [norm_smul, norm_basisE4_zero, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos hpos_v]
      rw [hvel_norm] at hbd
      have hcancel : (R / u ^ ((10000 : ℝ) / 9999)) ^ ((1 : ℝ) / 10000) *
          (((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999)) =
          ((10000 : ℝ) / 9999) * R ^ ((1 : ℝ) / 10000) := by
        have hup : 0 < u ^ ((10000 : ℝ) / 9999) := Real.rpow_pos_of_pos hu_pos _
        rw [div_eq_mul_inv, Real.mul_rpow hR.le (inv_nonneg.mpr hup.le),
          Real.inv_rpow hup.le, ← Real.rpow_mul hu_pos.le,
          ← Real.rpow_neg hu_pos.le]
        have hexp : -(((10000 : ℝ) / 9999) * ((1 : ℝ) / 10000)) = -((1 : ℝ) / 9999) := by
          norm_num
        rw [hexp]
        have hprod : u ^ (-((1 : ℝ) / 9999)) * u ^ ((1 : ℝ) / 9999) = 1 := by
          rw [← Real.rpow_add hu_pos]
          norm_num
        calc R ^ ((1 : ℝ) / 10000) * u ^ (-((1 : ℝ) / 9999)) *
              (((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))
            = ((10000 : ℝ) / 9999) * R ^ ((1 : ℝ) / 10000) *
                (u ^ (-((1 : ℝ) / 9999)) * u ^ ((1 : ℝ) / 9999)) := by ring
          _ = ((10000 : ℝ) / 9999) * R ^ ((1 : ℝ) / 10000) := by rw [hprod, mul_one]
      refine le_trans hbd ?_
      have heq_rhs : 7 * Λ ^ 2 * A.C_boot *
          (R / u ^ ((10000 : ℝ) / 9999)) ^ ((1 : ℝ) / 10000) *
          (((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999)) = M_c := by
        calc _ = 7 * Λ ^ 2 * A.C_boot *
              ((R / u ^ ((10000 : ℝ) / 9999)) ^ ((1 : ℝ) / 10000) *
                (((10000 : ℝ) / 9999) * u ^ ((1 : ℝ) / 9999))) := by ring
          _ = 7 * Λ ^ 2 * A.C_boot * (((10000 : ℝ) / 9999) * R ^ ((1 : ℝ) / 10000)) := by
              rw [hcancel]
          _ = M_c := by dsimp only [M_c, K₀]; ring
      rw [heq_rhs]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hqc_d hqc_bd (convex_Icc a_l b_r)
      ⟨min_le_left u₁ u₂, le_max_left u₁ u₂⟩
      ⟨min_le_right u₁ u₂, le_max_right u₁ u₂⟩
  -- 3. Cauchy convergence along `u_seq n = u₀ / (n + 2)` to `p_tip = (s_tip, y_tip)`.
  let u_seq : ℕ → ℝ := fun n => u₀ / ((n : ℝ) + 2)
  have hu_seq_Ioo : ∀ n : ℕ, u_seq n ∈ Ioo 0 u₀ := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨div_pos hu₀_pos (by linarith), div_lt_self hu₀_pos hden⟩
  have hu_seq_tend : Filter.Tendsto u_seq Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let p_seq : ℕ → ℝ × Vec3 := fun n => E_inv (q_c (u_seq n))
  have hp_seq_cauchy : CauchySeq p_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε_pos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_seq_tend (ε / (2 * M_c))
      (div_pos hε_pos (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hcentral_lip (u_seq n) (hu_seq_Ioo n) (u_seq m) (hu_seq_Ioo m)
    have h2 : ‖u_seq m - u_seq n‖ < ε / M_c := by
      have hm0 := hN m hm
      have hn0 := hN n hn
      rw [Real.dist_eq, sub_zero] at hm0 hn0
      rw [Real.norm_eq_abs]
      calc |u_seq m - u_seq n|
          ≤ |u_seq m| + |u_seq n| := abs_sub _ _
        _ < ε / (2 * M_c) + ε / (2 * M_c) := add_lt_add hm0 hn0
        _ = ε / M_c := by ring
    calc ‖p_seq m - p_seq n‖
        ≤ M_c * ‖u_seq m - u_seq n‖ := h1
      _ < M_c * (ε / M_c) := mul_lt_mul_of_pos_left h2 hMc_pos
      _ = ε := mul_div_cancel₀ ε hMc_pos.ne'
  obtain ⟨p_tip, hp_tip_tend⟩ := cauchySeq_tendsto_of_complete hp_seq_cauchy
  let s_tip : ℝ := p_tip.1
  let y_tip : Vec3 := p_tip.2
  have hp_tip_eq : p_tip = (s_tip, y_tip) := rfl
  -- Bound `‖E_inv (q_c u) - p_tip‖ ≤ M_c * u` for all `u ∈ Ioo 0 u₀`.
  have hcentral_to_tip : ∀ u ∈ Ioo 0 u₀, ‖E_inv (q_c u) - p_tip‖ ≤ M_c * u := by
    intro u hu
    have hlim_l : Filter.Tendsto (fun n => ‖E_inv (q_c u) - p_seq n‖)
        Filter.atTop (nhds ‖E_inv (q_c u) - p_tip‖) :=
      ((tendsto_const_nhds.sub hp_tip_tend).norm)
    have hlim_r : Filter.Tendsto (fun n => M_c * ‖u - u_seq n‖)
        Filter.atTop (nhds (M_c * u)) := by
      have h1 := ((tendsto_const_nhds (x := u)).sub hu_seq_tend).norm.const_mul M_c
      simpa only [sub_zero, Real.norm_of_nonneg hu.1.le] using h1
    have hdiff_nn : 0 ≤ M_c * u - ‖E_inv (q_c u) - p_tip‖ :=
      ge_of_tendsto (hlim_r.sub hlim_l)
        (Filter.Eventually.of_forall fun n =>
          sub_nonneg.mpr (hcentral_lip (u_seq n) (hu_seq_Ioo n) u hu))
    linarith only [hdiff_nn]
  -- Global tip convergence rate on `fullOpenCone4 A.a`.
  have hglobal_tip_bd : ∀ q ∈ fullOpenCone4 A.a,
      ‖E_inv q - p_tip‖ ≤
        15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000) * (-q 0) ^ ((9999 : ℝ) / 10000) := by
    intro q hq
    let u := (-q 0) ^ ((9999 : ℝ) / 10000)
    have hneg_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hneg_lt : -q 0 < A.a := by linarith [hq.1]
    have hu_Ioo : u ∈ Ioo 0 u₀ :=
      ⟨Real.rpow_pos_of_pos hneg_pos _,
       Real.rpow_lt_rpow hneg_pos.le hneg_lt (by norm_num)⟩
    have hqcu_eq : q_c u = mkSpacetimePt4 (q 0) 0 := by
      dsimp only [q_c, u]
      rw [← Real.rpow_mul hneg_pos.le]
      have hexp : ((9999 : ℝ) / 10000) * ((10000 : ℝ) / 9999) = 1 := by norm_num
      rw [hexp, Real.rpow_one, neg_neg]
    have h1 := hslice_shrink q hq
    have h2 := hcentral_to_tip u hu_Ioo
    rw [hqcu_eq] at h2
    have htri : ‖E_inv q - p_tip‖ ≤
        ‖E_inv q - E_inv (mkSpacetimePt4 (q 0) 0)‖ +
          ‖E_inv (mkSpacetimePt4 (q 0) 0) - p_tip‖ := by
      have h := norm_add_le (E_inv q - E_inv (mkSpacetimePt4 (q 0) 0))
        (E_inv (mkSpacetimePt4 (q 0) 0) - p_tip)
      rwa [sub_add_sub_cancel] at h
    have h15 : K₀ + M_c ≤ 15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000) := by
      dsimp only [M_c, K₀]
      have hpos_prod : 0 ≤ Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000) := by
        have := Real.rpow_pos_of_pos hR ((1 : ℝ) / 10000)
        positivity
      nlinarith only [hpos_prod]
    have hu_nn : 0 ≤ u := hu_Ioo.1.le
    calc ‖E_inv q - p_tip‖
        ≤ (K₀ + M_c) * u := by dsimp only [u] at h2 ⊢; linarith only [htri, h1, h2]
      _ ≤ (15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)) * u :=
          mul_le_mul_of_nonneg_right h15 hu_nn
  -- 4. Quarter-cone crossing gives `0 < s_tip`, `y_tip ∈ ball 0 A.a`, and `s_tip = L y_tip`.
  have hp_seq_full : ∀ n : ℕ, p_seq n ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
    fun n => hbij_inv.mapsTo (hqc_mem (u_seq n) (hu_seq_Ioo n))
  have hs_seq_tend : Filter.Tendsto (fun n => (p_seq n).1) Filter.atTop (nhds s_tip) :=
    continuous_fst.continuousAt.tendsto.comp hp_tip_tend
  have hy_seq_tend : Filter.Tendsto (fun n => (p_seq n).2) Filter.atTop (nhds y_tip) :=
    continuous_snd.continuousAt.tendsto.comp hp_tip_tend
  have hy_tip_cb : y_tip ∈ Metric.closedBall (0 : Vec3) A.a :=
    Metric.isClosed_closedBall.mem_of_tendsto hy_seq_tend
      (Filter.Eventually.of_forall fun n =>
        Metric.ball_subset_closedBall (hp_seq_full n).2.1)
  have hs_tip_le_L : s_tip ≤ L y_tip := by
    have hL_seq_tend : Filter.Tendsto (fun n => L (p_seq n).2) Filter.atTop (nhds (L y_tip)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε_pos
      obtain ⟨δ, hδ_pos, hL_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hL_cont y_tip hy_tip_cb) ε hε_pos
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_seq_tend δ hδ_pos
      exact ⟨N, fun n hn =>
        hL_ball (Metric.ball_subset_closedBall (hp_seq_full n).2.1) (hN n hn)⟩
    have hdiff_nn : 0 ≤ L y_tip - s_tip :=
      ge_of_tendsto (hL_seq_tend.sub hs_seq_tend)
        (Filter.Eventually.of_forall fun n => sub_nonneg.mpr (hp_seq_full n).2.2.le)
    linarith only [hdiff_nn]
  -- Show `0 < s_tip` by crossing `t = -3 * A.a / 4` inside `𝒟_trunc(A.a / 2)`.
  have hs_tip_pos : 0 < s_tip := by
    let r_half : ℝ := A.a / 2
    have hr_half_pos : 0 < r_half := half_pos A.ha_pos
    let M_half : ℝ := Λ * A.C_boot * (R / r_half) ^ ((1 : ℝ) / 10000)
    have hM_half_pos : 0 < M_half := by
      dsimp only [M_half]
      have := Real.rpow_pos_of_pos (div_pos hR hr_half_pos) ((1 : ℝ) / 10000)
      positivity
    have hqc_tend0 : Filter.Tendsto (fun n => q_c (u_seq n)) Filter.atTop (nhds 0) := by
      have hrpow0 : Filter.Tendsto (fun n => (u_seq n) ^ ((10000 : ℝ) / 9999))
          Filter.atTop (nhds 0) := by
        have hc := (Real.continuousAt_rpow_const 0 ((10000 : ℝ) / 9999)
          (Or.inr (by norm_num))).tendsto.comp hu_seq_tend
        rwa [Real.zero_rpow (by norm_num)] at hc
      have hfn : (fun n => q_c (u_seq n)) =
          fun n => (-((u_seq n) ^ ((10000 : ℝ) / 9999))) • basisE4 0 := by
        funext n; dsimp only [q_c]; rw [mkSpacetimePt4_linear_decomp]
        have h00 : mkSpacetimePt4 0 0 = 0 := by
          apply PiLp.ext; intro μ; fin_cases μ <;> simp [mkSpacetimePt4]
        rw [h00, add_zero]
      rw [hfn]
      simpa only [neg_zero, zero_smul] using hrpow0.neg.smul_const (basisE4 0)
    have ht_seq_tend0 : Filter.Tendsto (fun n => (q_c (u_seq n)) 0) Filter.atTop (nhds 0) :=
      (coordCLM4 0).continuous.continuousAt.tendsto.comp hqc_tend0
    have hev_above : ∀ᶠ n in Filter.atTop, -(A.a / 2) < (q_c (u_seq n)) 0 :=
      (tendsto_order.mp ht_seq_tend0).1 (-(A.a / 2)) (by linarith [A.ha_pos])
    have hev_lower : ∀ᶠ n in Filter.atTop, (A.a / 4) / M_half ≤ (p_seq n).1 := by
      filter_upwards [hev_above] with n hn_gt
      let s_n := (p_seq n).1
      let y_n := (p_seq n).2
      have hpn_full : (s_n, y_n) ∈ patchFullDomain R A.a A.𝒟_open A.Z := hp_seq_full n
      have hEn : patchPos4 A.Z (s_n, y_n) = q_c (u_seq n) :=
        hright_inv (q_c (u_seq n)) (hqc_mem (u_seq n) (hu_seq_Ioo n))
      have hf_n := (hfull_iff (s_n, y_n)).mp hpn_full
      have hy_n_cb := hf_n.2.1
      have hs_n_adm := hf_n.2.2.1
      have hy_n_adm := A.hball_Y y_n hy_n_cb
      have hp0_n := (hinit0 y_n hy_n_adm).1
      have hfr0_n := (hinit0 y_n hy_n_adm).2.1
      obtain ⟨hU0_p, hcomp_p, _, _⟩ :=
        patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
          A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_n_adm hf_n.1.le
          (fun τ hτ => (hs_n_adm.2 τ hτ).1)
      have hcont_t : ContinuousOn (fun τ => (patchPos4 A.Z (τ, y_n)) 0) (Icc 0 s_n) :=
        fun τ hτ => ((hcomp_p τ hτ 0).hasDerivWithinAt).continuousWithinAt
      have hmono_t : MonotoneOn (fun τ => (patchPos4 A.Z (τ, y_n)) 0) (Icc 0 s_n) :=
        (strictMonoOn_of_deriv_pos (convex_Icc 0 s_n) hcont_t fun τ hτ => by
          rw [(hcomp_p τ (interior_subset hτ) 0).deriv]
          exact hU0_p τ (interior_subset hτ)).monotoneOn
      have ht0_val : (patchPos4 A.Z (0, y_n)) 0 = -A.a := by
        rw [hp0_n, mkSpacetimePt4_zero]
      have hts_val : -(A.a / 2) < (patchPos4 A.Z (s_n, y_n)) 0 := by
        rwa [hEn]
      have htarget_mem : -(3 * A.a / 4) ∈
          Icc ((patchPos4 A.Z (0, y_n)) 0) ((patchPos4 A.Z (s_n, y_n)) 0) := by
        rw [ht0_val]
        exact ⟨by linarith [A.ha_pos], by linarith [A.ha_pos, hts_val]⟩
      obtain ⟨τ_n, hτ_Icc, hτ_eq⟩ :=
        intermediate_value_Icc hf_n.1.le hcont_t htarget_mem
      dsimp only at hτ_eq
      have hτ_pos : 0 < τ_n := by
        refine lt_of_le_of_ne hτ_Icc.1 fun h0 => ?_
        rw [← h0, ht0_val] at hτ_eq
        linarith [A.ha_pos, hτ_eq]
      have hz0_pos : (state20Pos (A.Z (0, y_n))) 0 = -A.a := ht0_val
      have hz0_vel : state20Frame (A.Z (0, y_n)) 0 =
          admObserverVec4 (dev.pullbackMetric Φ) (state20Pos (A.Z (0, y_n))) := by
        change patchFrame4 A.Z (0, y_n) 0 =
          admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (0, y_n))
        rw [hp0_n, hfr0_n 0, initLorentzFrame4_zero]
      have hτ_adm : τ_n ∈ patchRayAdmSet R A.𝒟_open A.Z y_n :=
        (hbasic y_n hy_n_cb).2.1 hτ_pos.le hτ_Icc.2 hs_n_adm
      have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W.toShrinkingVacuumEndWindow4
        A.ha_pos A.ha_le_R hτ_pos.le hz0_pos hz0_vel
        (fun τ hτ => (hτ_adm.2 τ hτ).2)
        (fun τ hτ => (A.hZ_ode (τ, y_n) (hτ_adm.2 τ hτ).1).hasDerivWithinAt)
      let φ_u : ℝ → ℝ := fun τ => M_half * τ - (patchPos4 A.Z (τ, y_n)) 0
      have hφ_c : ContinuousOn φ_u (Icc 0 τ_n) :=
        (continuousOn_id.const_mul M_half).sub (hcont_t.mono (Icc_subset_Icc_right hτ_Icc.2))
      have hφ_d : ∀ τ ∈ interior (Icc 0 τ_n),
          HasDerivWithinAt φ_u (M_half - patchFrame4 A.Z (τ, y_n) 0 0)
            (interior (Icc 0 τ_n)) τ := fun τ hτ =>
        (((hasDerivAt_id τ).const_mul M_half).congr_deriv (mul_one M_half)).hasDerivWithinAt.sub
          ((hcomp_p τ ⟨(interior_subset hτ).1, le_trans (interior_subset hτ).2 hτ_Icc.2⟩
            0).hasDerivWithinAt)
      have hφ_nn : ∀ τ ∈ interior (Icc 0 τ_n),
          0 ≤ M_half - patchFrame4 A.Z (τ, y_n) 0 0 := by
        intro τ hτ
        have hc := interior_subset hτ
        have hsub_adm : τ ∈ patchRayAdmSet R A.𝒟_open A.Z y_n :=
          (hbasic y_n hy_n_cb).2.1 hc.1 hc.2 hτ_adm
        have hrb := A.hray_bounds hy_n_cb hc.1 hsub_adm.2
        have hb_le := hrb.2.2.2.2.1
        have hb_eq_nU := (hb_all τ hc).2.1
        have hn_ge := (W.lapse_bounds (patchPos4 A.Z (τ, y_n)) (hτ_adm.2 τ hc).2).2.1
        have hn_pos : 0 < admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n)) :=
          lt_of_lt_of_le (inv_pos.mpr hΛ_pos) hn_ge
        have hle_τn : (patchPos4 A.Z (τ, y_n)) 0 ≤ (patchPos4 A.Z (τ_n, y_n)) 0 :=
          hmono_t ⟨hc.1, le_trans hc.2 hτ_Icc.2⟩ hτ_Icc hc.2
        have hr_le_neg : r_half ≤ -(patchPos4 A.Z (τ, y_n)) 0 := by
          dsimp only [r_half]; linarith [hle_τn, hτ_eq, A.ha_pos]
        have hneg_p : 0 < -(patchPos4 A.Z (τ, y_n)) 0 := lt_of_lt_of_le hr_half_pos hr_le_neg
        have hrpow_le : (R / (-(patchPos4 A.Z (τ, y_n)) 0)) ^ ((1 : ℝ) / 10000) ≤
            (R / r_half) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hR.le hr_half_pos hr_le_neg) (by norm_num)
        have hRr_pos : 0 < (R / r_half) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_pos_of_pos (div_pos hR hr_half_pos) _
        have hU0_eq : patchFrame4 A.Z (τ, y_n) 0 0 =
            (- dotProduct (patchFrame4 A.Z (τ, y_n) 0)
              (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n))).mulVec
                (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n))))) /
              admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n)) := by
          have heq : - dotProduct (patchFrame4 A.Z (τ, y_n) 0)
              (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n))).mulVec
                (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n)))) =
              admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y_n)) *
                patchFrame4 A.Z (τ, y_n) 0 0 := hb_eq_nU
          rw [heq, mul_div_cancel_left₀ _ hn_pos.ne']
        have hU0_le : patchFrame4 A.Z (τ, y_n) 0 0 ≤ M_half := by
          rw [hU0_eq]
          calc _ ≤ (A.C_boot * (R / r_half) ^ ((1 : ℝ) / 10000)) / Λ⁻¹ :=
                div_le_div₀ (by positivity)
                  (le_trans hb_le (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le))
                  (inv_pos.mpr hΛ_pos) hn_ge
            _ = M_half := by dsimp only [M_half]; rw [div_inv_eq_mul]; ring
        linarith only [hU0_le]
      have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ_n) hφ_c hφ_d hφ_nn
        ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le
      dsimp only [φ_u] at hle
      rw [ht0_val, hτ_eq, mul_zero, zero_sub] at hle
      have hτ_ge : (A.a / 4) / M_half ≤ τ_n :=
        (div_le_iff₀ hM_half_pos).mpr (by linarith only [hle])
      exact le_trans hτ_ge hτ_Icc.2
    exact lt_of_lt_of_le (div_pos (by linarith [A.ha_pos]) hM_half_pos)
      (ge_of_tendsto hs_seq_tend hev_lower)
  have hL_tip_pos : 0 < L y_tip := lt_of_lt_of_le hs_tip_pos hs_tip_le_L
  have hy_tip_ball : y_tip ∈ Metric.ball (0 : Vec3) A.a := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖y_tip‖ ≤ A.a := by simpa [Metric.mem_closedBall] using hy_tip_cb
    refine lt_of_le_of_ne hle fun hnorm => ?_
    linarith [hrim y_tip hnorm, hL_tip_pos]
  -- Helper: `q_c (u_seq n) → 0` forbids `p_tip ∈ A.𝒟_open` with `patchPos4 A.Z p_tip ∈ shrinkingCone4 R`
  -- or `patchPos4 A.Z p_tip ∈ fullOpenCone4 A.a`.
  have hqc_tend0_again : Filter.Tendsto (fun n => q_c (u_seq n)) Filter.atTop (nhds 0) := by
    have hrpow0 : Filter.Tendsto (fun n => (u_seq n) ^ ((10000 : ℝ) / 9999))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuousAt_rpow_const 0 ((10000 : ℝ) / 9999)
        (Or.inr (by norm_num))).tendsto.comp hu_seq_tend
      rwa [Real.zero_rpow (by norm_num)] at hc
    have hfn : (fun n => q_c (u_seq n)) =
        fun n => (-((u_seq n) ^ ((10000 : ℝ) / 9999))) • basisE4 0 := by
      funext n; dsimp only [q_c]; rw [mkSpacetimePt4_linear_decomp]
      have h00 : mkSpacetimePt4 0 0 = 0 := by
        apply PiLp.ext; intro μ; fin_cases μ <;> simp [mkSpacetimePt4]
      rw [h00, add_zero]
    rw [hfn]
    simpa only [neg_zero, zero_smul] using hrpow0.neg.smul_const (basisE4 0)
  have hnot_D_neg : ∀ (hp_D : p_tip ∈ A.𝒟_open),
      (patchPos4 A.Z p_tip) 0 = 0 := by
    intro hp_D
    have hcont_tip : ContinuousAt (patchPos4 A.Z) p_tip :=
      hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hp_D)
    have ht1 : Filter.Tendsto (fun n => patchPos4 A.Z (p_seq n))
        Filter.atTop (nhds (patchPos4 A.Z p_tip)) :=
      hcont_tip.tendsto.comp hp_tip_tend
    have hfn : (fun n => patchPos4 A.Z (p_seq n)) = fun n => q_c (u_seq n) := by
      funext n
      exact hright_inv (q_c (u_seq n)) (hqc_mem (u_seq n) (hu_seq_Ioo n))
    rw [hfn] at ht1
    have heq0 : patchPos4 A.Z p_tip = 0 := tendsto_nhds_unique ht1 hqc_tend0_again
    rw [heq0]; rfl
  have hs_tip_eq_L : s_tip = L y_tip := by
    refine le_antisymm hs_tip_le_L ?_
    by_contra hlt_L
    have hlt' : s_tip < L y_tip := lt_of_not_ge hlt_L
    have hp_tip_full : p_tip ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
      ⟨hs_tip_pos, hy_tip_ball, hlt'⟩
    have hq_full : patchPos4 A.Z p_tip ∈ fullOpenCone4 A.a :=
      ((hfull_iff p_tip).mp hp_tip_full).2.2.2
    have h0 := hnot_D_neg (hfull_sub hp_tip_full)
    linarith [hq_full.2.1, h0]
  have htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (𝓝[<] (L y_tip)) (nhds 0) := by
    rcases hdichot y_tip hy_tip_ball with ⟨hD_L, hcone_L, _⟩ | htend
    · exfalso
      have hp_eq : (L y_tip, y_tip) = p_tip := by
        rw [hp_tip_eq, hs_tip_eq_L]
      rw [hp_eq] at hD_L hcone_L
      have h0 := hnot_D_neg hD_L
      linarith [hcone_L.2.1, h0]
    · exact htend
  -- 5. Uniqueness of `y_tip` among tip rays in `ball 0 A.a`.
  have htip_unique : ∀ y ∈ Metric.ball (0 : Vec3) A.a,
      Filter.Tendsto (fun s => patchPos4 A.Z (s, y)) (𝓝[<] (L y)) (nhds 0) →
      y = y_tip := by
    intro y hy_ball hy_tend
    obtain ⟨hLy_pos, _, _⟩ := hint_ball y hy_ball
    have hnorm_zero : ‖y - y_tip‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have ht0 : Filter.Tendsto (fun s => -(patchPos4 A.Z (s, y)) 0)
          (𝓝[<] (L y)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun s => -(patchPos4 A.Z (s, y)) 0)
            (𝓝[<] (L y)) (nhds (-0)) :=
          (((coordCLM4 0).continuous.continuousAt (x := (0 : SpacetimePt4))).tendsto.comp hy_tend).neg
        rwa [neg_zero] at h1
      have hrpow_t0 : Filter.Tendsto
          (fun s => (15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)) *
            (-(patchPos4 A.Z (s, y)) 0) ^ ((9999 : ℝ) / 10000))
          (𝓝[<] (L y)) (nhds 0) := by
        have hc := ((Real.continuousAt_rpow_const 0 ((9999 : ℝ) / 10000)
          (Or.inr (by norm_num))).tendsto.comp ht0).const_mul
          (15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000))
        rwa [Real.zero_rpow (by norm_num), mul_zero] at hc
      have hev_bd : ∀ᶠ s in 𝓝[<] (L y),
          ‖y - y_tip‖ ≤ (15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)) *
            (-(patchPos4 A.Z (s, y)) 0) ^ ((9999 : ℝ) / 10000) := by
        filter_upwards [Ioo_mem_nhdsLT hLy_pos] with s hs
        have hp_full : (s, y) ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
          ⟨hs.1, hy_ball, hs.2⟩
        have hq_full := ((hfull_iff (s, y)).mp hp_full).2.2.2
        have hbd := hglobal_tip_bd (patchPos4 A.Z (s, y)) hq_full
        have hli : E_inv (patchPos4 A.Z (s, y)) = (s, y) := hleft_inv (s, y) hp_full
        rw [hli, hp_tip_eq] at hbd
        exact le_trans (le_max_right |s - s_tip| ‖y - y_tip‖) hbd
      exact ge_of_tendsto hrpow_t0 hev_bd
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (L y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (L y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (L y, y))‖ = -(patchPos4 A.Z (L y, y)) 0 := by
    intro y hy_ball hne
    rcases hdichot y hy_ball with hlat | htend
    · exact hlat
    · exact (hne (htip_unique y hy_ball htend)).elim
  refine ⟨y_tip, hy_tip_ball, hL_tip_pos, ?_, htip_tend0, htip_unique, hoff_tip_lat⟩
  intro q hq
  have hbd := hglobal_tip_bd q hq
  rwa [hp_tip_eq, hs_tip_eq_L] at hbd

/-! ### 3B.3. `C^∞` Smoothness and Strict Spacelike Gradient Margin of `patchStopTime` on `ball 0 A.a \ {y_*}` -/

/-- **`C^∞` Regularity and Strict Spacelike Gradient Margin of `patchStopTime` Away From `y_tip`**:
For the unique interior tip label `y_tip ∈ Metric.ball (0 : Vec3) A.a` of
`patchGlobalInv4_unique_interior_tip`, on the punctured open ball
`S_lat := Metric.ball (0 : Vec3) A.a \ {y_tip}`:
1. `ContDiffOn ℝ ⊤ (patchStopTime R A.𝒟_open A.Z) S_lat`;
2. for every `y ∈ S_lat` and every nonzero `w : Vec3` (`w ≠ 0`),
   `(fderiv ℝ (patchStopTime R A.𝒟_open A.Z) y w) ^ 2 <
     dotProduct (fun i => w i)
       ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z (patchStopTime R A.𝒟_open A.Z y, y)).mulVec
         (fun i => w i))`. -/
theorem patchStopTime_smooth_and_strict_spacelike_off_tip {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0) :
    let L := patchStopTime R A.𝒟_open A.Z
    let S_lat : Set Vec3 := Metric.ball (0 : Vec3) A.a \ {y_tip}
    ContDiffOn ℝ (⊤ : ℕ∞) L S_lat ∧
    (∀ y ∈ S_lat, ∀ w : Vec3, w ≠ 0 →
      (fderiv ℝ L y w) ^ 2 <
        dotProduct (fun i => w i)
          ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z (L y, y)).mulVec (fun i => w i))) := by
  intro L S_lat
  have hS_open : IsOpen S_lat := Metric.isOpen_ball.sdiff isClosed_singleton
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, _⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨_, _, hint_ball, _, _, _⟩ := patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨_, hL_cont⟩ := patchStopTime_lipschitzOn dev hΛ W A
  -- Lateral level-set function `Φ_lat (y, s) = E(s, y)_0 + √(∑_i E(s, y)_{spatialIdx4 i}²)`.
  let swap_clm : (Vec3 × ℝ) →L[ℝ] (ℝ × Vec3) :=
    (ContinuousLinearMap.snd ℝ Vec3 ℝ).prod (ContinuousLinearMap.fst ℝ Vec3 ℝ)
  let sq_sp : Vec3 × ℝ → ℝ := fun v =>
    ∑ i : Fin 3, ((patchPos4 A.Z (swap_clm v)) (spatialIdx4 i)) ^ 2
  let Φ_lat : Vec3 × ℝ → ℝ := fun v =>
    (patchPos4 A.Z (swap_clm v)) 0 + Real.sqrt (sq_sp v)
  have hΦ_eq_norm : ∀ (y : Vec3) (s : ℝ),
      Φ_lat (y, s) = (patchPos4 A.Z (s, y)) 0 + ‖spatialPart4 (patchPos4 A.Z (s, y))‖ := by
    intro y s
    dsimp only [Φ_lat, sq_sp, swap_clm]
    change (patchPos4 A.Z (s, y)) 0 +
      Real.sqrt (∑ i : Fin 3, ((patchPos4 A.Z (s, y)) (spatialIdx4 i)) ^ 2) = _
    congr 1
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  -- Pointwise `ContDiffAt ℝ ⊤ L y₀` on `y₀ ∈ S_lat` via `ContDiffAt.contDiffAt_implicitFunction`.
  have hL_cd_at : ∀ y₀ ∈ S_lat, ContDiffAt ℝ (⊤ : ℕ∞) L y₀ := by
    intro y₀ hy₀
    have hy₀_ball : y₀ ∈ Metric.ball (0 : Vec3) A.a := hy₀.1
    have hy₀_ne : y₀ ≠ y_tip := hy₀.2
    obtain ⟨hD₀, hcone₀, hlat₀⟩ := hoff_tip_lat y₀ hy₀_ball hy₀_ne
    obtain ⟨hL₀_pos, hIco₀, _⟩ := hint_ball y₀ hy₀_ball
    have hL₀_adm : L y₀ ∈ patchRayAdmSet R A.𝒟_open A.Z y₀ := by
      refine ⟨hL₀_pos.le, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = L y₀
      · subst hτ_eq; exact ⟨hD₀, hcone₀⟩
      · exact (hIco₀ τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩).2 τ ⟨hτ.1, le_rfl⟩
    let u₀ : Vec3 × ℝ := (y₀, L y₀)
    have hswap_u₀ : swap_clm u₀ = (L y₀, y₀) := rfl
    have hpos_swap_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Vec3 × ℝ => patchPos4 A.Z (swap_clm v)) u₀ :=
      (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds (by rwa [hswap_u₀]))).comp u₀ swap_clm.contDiff.contDiffAt
    have hsq_pos : 0 < sq_sp u₀ := by
      have h1 : Real.sqrt (sq_sp u₀) = ‖spatialPart4 (patchPos4 A.Z (L y₀, y₀))‖ := by
        have h := hΦ_eq_norm y₀ (L y₀)
        dsimp only [Φ_lat, u₀, swap_clm] at h ⊢
        change (patchPos4 A.Z (L y₀, y₀)) 0 + Real.sqrt (sq_sp u₀) =
          (patchPos4 A.Z (L y₀, y₀)) 0 + ‖spatialPart4 (patchPos4 A.Z (L y₀, y₀))‖ at h
        linarith only [h]
      rw [hlat₀] at h1
      have hneg_pos : 0 < -(patchPos4 A.Z (L y₀, y₀)) 0 := neg_pos.mpr hcone₀.2.1
      have h2 := pow_pos hneg_pos 2
      rw [← h1, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      exact h2
    have hsq_cd : ContDiffAt ℝ (⊤ : ℕ∞) sq_sp u₀ := by
      dsimp only [sq_sp]
      exact ContDiffAt.sum fun i _ =>
        (((coordCLM4 (spatialIdx4 i)).contDiff.contDiffAt.comp u₀ hpos_swap_cd).pow 2)
    have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ_lat u₀ :=
      ((coordCLM4 0).contDiff.contDiffAt.comp u₀ hpos_swap_cd).add
        (hsq_cd.sqrt hsq_pos.ne')
    -- Show `(fderiv ℝ Φ_lat u₀ ∘L inr) 1 = d_lat > 0`.
    have hU_causal : dotProduct (patchFrame4 A.Z (L y₀, y₀) 0)
        (((dev.pullbackMetric Φ) (patchPos4 A.Z (L y₀, y₀))).mulVec
          (patchFrame4 A.Z (L y₀, y₀) 0)) ≤ 0 := by
      have h0 := A.hZ_orth (L y₀, y₀) hD₀ 0 0
      have h1 : dotProduct (patchFrame4 A.Z (L y₀, y₀) 0)
          (((dev.pullbackMetric Φ) (patchPos4 A.Z (L y₀, y₀))).mulVec
            (patchFrame4 A.Z (L y₀, y₀) 0)) = -1 := by
        dsimp only [patchFrame4, patchPos4]
        simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
      linarith only [h1]
    obtain ⟨hU0_p, hcomp_p, _, _⟩ :=
      patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
        A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth
        (A.hball_Y y₀ (Metric.ball_subset_closedBall hy₀_ball)) hL₀_pos.le
        (fun τ hτ => (hL₀_adm.2 τ hτ).1)
    obtain ⟨hsp_ne, hd_lat_pos⟩ :=
      strict_lateral_outflow_of_zero_pos dev W hcone₀ hlat₀ hU_causal
        (hU0_p (L y₀) ⟨hL₀_pos.le, le_rfl⟩)
    let d_lat : ℝ :=
      patchFrame4 A.Z (L y₀, y₀) 0 0 +
        ∑ i : Fin 3,
          (spatialPart4 (patchPos4 A.Z (L y₀, y₀)) i /
            ‖spatialPart4 (patchPos4 A.Z (L y₀, y₀))‖) *
            patchFrame4 A.Z (L y₀, y₀) 0 (spatialIdx4 i)
    have h1d_lat : HasDerivAt (fun s : ℝ => Φ_lat (y₀, s)) d_lat (L y₀) := by
      have hfn : (fun s : ℝ => Φ_lat (y₀, s)) =
          fun s : ℝ => (patchPos4 A.Z (s, y₀)) 0 + ‖spatialPart4 (patchPos4 A.Z (s, y₀))‖ := by
        funext s; exact hΦ_eq_norm y₀ s
      rw [hfn]
      exact hasDerivAt_lateral_func4 (fun μ => hcomp_p (L y₀) ⟨hL₀_pos.le, le_rfl⟩ μ) hsp_ne
    let L_s : ℝ →L[ℝ] ℝ := fderiv ℝ Φ_lat u₀ ∘L ContinuousLinearMap.inr ℝ Vec3 ℝ
    have hLs1 : L_s 1 = d_lat := by
      have hΦ_diff : DifferentiableAt ℝ Φ_lat u₀ :=
        (hΦ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt (by norm_num)
      have hcurve : HasDerivAt (fun s : ℝ => (y₀, s)) ((0 : Vec3), (1 : ℝ)) (L y₀) :=
        ((hasDerivAt_const (L y₀) y₀).prodMk (hasDerivAt_id' (L y₀)))
      have hchain : HasDerivAt (fun s : ℝ => Φ_lat (y₀, s))
          ((fderiv ℝ Φ_lat u₀) (0, 1)) (L y₀) :=
        show HasDerivAt (Φ_lat ∘ fun s : ℝ => (y₀, s)) _ (L y₀) from
          hΦ_diff.hasFDerivAt.comp_hasDerivAt (L y₀) hcurve
      exact hchain.unique h1d_lat
    let A_lin : ℝ ≃ₗ[ℝ] ℝ :=
      { toFun := fun c => c * d_lat
        invFun := fun c => c / d_lat
        left_inv := fun c => mul_div_cancel_right₀ c hd_lat_pos.ne'
        right_inv := fun c => div_mul_cancel₀ c hd_lat_pos.ne'
        map_add' := fun c₁ c₂ => add_mul c₁ c₂ d_lat
        map_smul' := fun r c => by simp [smul_eq_mul, mul_assoc] }
    let A_cle : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := A_lin
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.div_const d_lat }
    have hif₂ : L_s.IsInvertible := ⟨A_cle, by
      ext
      rw [hLs1]
      simp [A_cle, A_lin]⟩
    have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    have hcd_imp := hΦ_cd.contDiffAt_implicitFunction hpn hif₂
    have hev_imp := hΦ_cd.eventually_apply_eq_iff_implicitFunction hpn hif₂
    have hL_cont_at : ContinuousAt L y₀ :=
      hL_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem hy₀_ball)
    have hgraph_cont : ContinuousAt (fun y : Vec3 => (y, L y)) y₀ :=
      continuousAt_id.prodMk hL_cont_at
    have hev_pull : ∀ᶠ y in nhds y₀,
        Φ_lat (y, L y) = Φ_lat u₀ ↔ hΦ_cd.implicitFunction hpn hif₂ y = L y :=
      hgraph_cont.eventually hev_imp
    have hΦ_u₀ : Φ_lat u₀ = 0 := by
      dsimp only [u₀]; rw [hΦ_eq_norm, hlat₀]; ring
    have hev_eq_L : L =ᶠ[nhds y₀] hΦ_cd.implicitFunction hpn hif₂ := by
      filter_upwards [hev_pull, hS_open.mem_nhds hy₀] with y hiff hy_S
      obtain ⟨_, _, hlat_y⟩ := hoff_tip_lat y hy_S.1 hy_S.2
      have hΦ_y : Φ_lat (y, L y) = Φ_lat u₀ := by
        rw [hΦ_eq_norm, hlat_y, hΦ_u₀]; ring
      exact (hiff.mp hΦ_y).symm
    exact hcd_imp.congr_of_eventuallyEq hev_eq_L
  have hL_cd_on : ContDiffOn ℝ (⊤ : ℕ∞) L S_lat :=
    fun y hy => (hL_cd_at y hy).contDiffWithinAt
  -- Strict spacelike gradient margin `(fderiv ℝ L y w)² < wᵀ h'(L y, y) w` for `w ≠ 0`.
  have hspacelike : ∀ y ∈ S_lat, ∀ w : Vec3, w ≠ 0 →
      (fderiv ℝ L y w) ^ 2 <
        dotProduct (fun i => w i)
          ((patchSyncMetric3 (dev.pullbackMetric Φ) A.Z (L y, y)).mulVec (fun i => w i)) := by
    intro y₀ hy₀ w hw_ne
    obtain ⟨hD₀, hcone₀, hlat₀⟩ := hoff_tip_lat y₀ hy₀.1 hy₀.2
    obtain ⟨hL₀_pos, hIco₀, _⟩ := hint_ball y₀ hy₀.1
    have hL₀_adm : L y₀ ∈ patchRayAdmSet R A.𝒟_open A.Z y₀ := by
      refine ⟨hL₀_pos.le, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = L y₀
      · subst hτ_eq; exact ⟨hD₀, hcone₀⟩
      · exact (hIco₀ τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩).2 τ ⟨hτ.1, le_rfl⟩
    let p₀ : ℝ × Vec3 := (L y₀, y₀)
    let q₀ : SpacetimePt4 := patchPos4 A.Z p₀
    have hsp₀_ne : spatialPart4 q₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlat₀
      linarith [hcone₀.2.1, hlat₀]
    have hL_diff : DifferentiableAt ℝ L y₀ :=
      ((hL_cd_at y₀ hy₀).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt
        (by norm_num)
    let σ_w : ℝ := fderiv ℝ L y₀ w
    let γ_w : ℝ → ℝ × Vec3 := fun ξ => (L (y₀ + ξ • w), y₀ + ξ • w)
    have hγw_0 : γ_w 0 = p₀ := by
      dsimp only [γ_w, p₀]; simp
    have hγw_d : HasDerivAt γ_w (σ_w, w) 0 := by
      have hlin_d : HasDerivAt (fun ξ : ℝ => y₀ + ξ • w) w 0 :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y₀).congr_deriv (by simp)
      have hLw_d : HasDerivAt (fun ξ : ℝ => L (y₀ + ξ • w)) σ_w 0 := by
        have hfd : HasFDerivAt L (fderiv ℝ L y₀) (y₀ + (0 : ℝ) • w) := by
          simpa using hL_diff.hasFDerivAt
        exact show HasDerivAt (L ∘ fun ξ : ℝ => y₀ + ξ • w) _ 0 from
          hfd.comp_hasDerivAt 0 hlin_d
      exact hLw_d.prodMk hlin_d
    obtain ⟨hstrict₀, _, _, hquad₀⟩ :=
      patchPos4_fderiv_and_gauss_quad dev W.toShrinkingVacuumEndWindow4 A hD₀
    let X_tan : Fin 4 → ℝ := fun μ => (fderiv ℝ (patchPos4 A.Z) p₀ (σ_w, w)) μ
    have hγE_d : ∀ μ : Fin 4,
        HasDerivAt (fun ξ => (patchPos4 A.Z (γ_w ξ)) μ) (X_tan μ) 0 := by
      intro μ
      have h1 : HasFDerivAt (patchPos4 A.Z) (fderiv ℝ (patchPos4 A.Z) p₀) (γ_w 0) :=
        hγw_0.symm ▸ hstrict₀.hasFDerivAt
      have hd_E : HasDerivAt (fun ξ => patchPos4 A.Z (γ_w ξ))
          (fderiv ℝ (patchPos4 A.Z) p₀ (σ_w, w)) 0 :=
        show HasDerivAt ((patchPos4 A.Z) ∘ γ_w) _ 0 from
          h1.comp_hasDerivAt 0 hγw_d
      exact (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hd_E
    let f_w : ℝ → ℝ := fun ξ =>
      (patchPos4 A.Z (γ_w ξ)) 0 + ‖spatialPart4 (patchPos4 A.Z (γ_w ξ))‖
    have hfw_d1 : HasDerivAt f_w
        (X_tan 0 + ∑ i : Fin 3,
          (spatialPart4 q₀ i / ‖spatialPart4 q₀‖) * X_tan (spatialIdx4 i)) 0 := by
      have hd := hasDerivAt_lateral_func4 hγE_d (by rwa [hγw_0])
      rwa [hγw_0] at hd
    have hfw_ev0 : f_w =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
      have hcont_lin : ContinuousAt (fun ξ : ℝ => y₀ + ξ • w) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hmem_S : ∀ᶠ ξ in nhds (0 : ℝ), y₀ + ξ • w ∈ S_lat :=
        hcont_lin.eventually (hS_open.mem_nhds (by simpa using hy₀))
      filter_upwards [hmem_S] with ξ hξ_S
      obtain ⟨_, _, hlat_ξ⟩ := hoff_tip_lat (y₀ + ξ • w) hξ_S.1 hξ_S.2
      dsimp only [f_w, γ_w]
      linarith only [hlat_ξ]
    have hfw_d0 : HasDerivAt f_w 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfw_ev0
    have hlat_ann : X_tan 0 + ∑ i : Fin 3,
        (spatialPart4 q₀ i / ‖spatialPart4 q₀‖) * X_tan (spatialIdx4 i) = 0 :=
      hfw_d1.unique hfw_d0
    -- `X_tan ≠ 0` by invertibility of `fderiv ℝ (patchPos4 A.Z) p₀` and `w ≠ 0`.
    have hX_ne : X_tan ≠ 0 := by
      obtain ⟨DE_equiv, hstrict_eq, _⟩ :=
        (A.hray_bounds (Metric.ball_subset_closedBall hy₀.1) hL₀_pos.le
          hL₀_adm.2).2.2.2.2.2.2.2.2.2.2.2.1
      have hfd_eq : fderiv ℝ (patchPos4 A.Z) p₀ = (DE_equiv : (ℝ × Vec3) →L[ℝ] SpacetimePt4) :=
        hstrict_eq.hasFDerivAt.fderiv
      intro hX0
      have hpt0 : fderiv ℝ (patchPos4 A.Z) p₀ (σ_w, w) = 0 := by
        apply PiLp.ext; intro μ; exact congrFun hX0 μ
      rw [hfd_eq] at hpt0
      have hsw0 : (σ_w, w) = 0 := DE_equiv.injective (by simpa using hpt0)
      exact hw_ne (congrArg Prod.snd hsw0)
    -- `X_tan` cannot be causal (`X_tanᵀ g4 X_tan ≤ 0`), hence is strictly spacelike (`> 0`).
    have hX_spacelike : 0 < dotProduct X_tan (((dev.pullbackMetric Φ) q₀).mulVec X_tan) := by
      by_contra hnot_pos
      have hX_causal : dotProduct X_tan (((dev.pullbackMetric Φ) q₀).mulVec X_tan) ≤ 0 :=
        le_of_not_gt hnot_pos
      have hX0_ne : X_tan 0 ≠ 0 :=
        causal_vec_zero_ne_zero_of_spatial_posDef (W.spatial_posDef q₀ hcone₀) hX_ne hX_causal
      rcases lt_or_gt_of_ne hX0_ne with hX0_neg | hX0_pos
      · let negX : Fin 4 → ℝ := -X_tan
        have hnegX_causal : dotProduct negX (((dev.pullbackMetric Φ) q₀).mulVec negX) ≤ 0 := by
          dsimp only [negX]
          rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
          exact hX_causal
        have hnegX0_pos : 0 < negX 0 := by
          change 0 < -X_tan 0; linarith only [hX0_neg]
        obtain ⟨_, hd_pos⟩ :=
          strict_lateral_outflow_of_zero_pos dev W hcone₀ hlat₀ hnegX_causal hnegX0_pos
        have hsum_neg : negX 0 + ∑ i : Fin 3,
            (spatialPart4 q₀ i / ‖spatialPart4 q₀‖) * negX (spatialIdx4 i) =
            -(X_tan 0 + ∑ i : Fin 3,
              (spatialPart4 q₀ i / ‖spatialPart4 q₀‖) * X_tan (spatialIdx4 i)) := by
          change -X_tan 0 + ∑ i : Fin 3,
              (spatialPart4 q₀ i / ‖spatialPart4 q₀‖) * (-X_tan (spatialIdx4 i)) = _
          simp only [Fin.sum_univ_three]; ring
        linarith only [hd_pos, hsum_neg, hlat_ann]
      · obtain ⟨_, hd_pos⟩ :=
          strict_lateral_outflow_of_zero_pos dev W hcone₀ hlat₀ hX_causal hX0_pos
        linarith only [hd_pos, hlat_ann]
    have hq_val := hquad₀ σ_w w
    dsimp only [X_tan, q₀, p₀, σ_w] at hX_spacelike hq_val
    linarith only [hX_spacelike, hq_val]
  exact ⟨hL_cd_on, hspacelike⟩

end TruthMines.VacuumShrinkingEndContinuation
end
