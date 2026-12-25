module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.SmoothExtremalKerrUniqueness.ExteriorMonodromy4

/-!
# Asymptotic `SO(3)` Rotational Structure and Global Outer Bochner Linearization of `A.Z`

Establishes the `r → ∞` asymptotic structure of the global smooth `2π`-periodic exterior rotational
Killing flow `(A.Z, A.Φ)` (`A : GlobalSmoothExteriorAxisymmetry4 S`) in the stationary
asymptotically flat outer end chart `stationaryEndMap4 S.τ_end S.Φ_end` on
`stationaryCylinder4 (exteriorBall3 S.R_end)`:

1. **Pulled-Back End Killing Field & Coordinate Second-Derivative Decay
   (`endKillingVec4`, `isKillingField4_endKillingVec4`, `pderiv2_endKillingVec4_bound`)**:
   Pulls `A.Z` back across `stationaryEndMap4 S.τ_end S.Φ_end` to `Z_end` on
   `endCylinder4 S.R_end`, proves `IsKillingField4 Z_end g_end` and `pderiv4 0 Z_end = 0`, and
   combines the coordinate Killing identity
   `∂_α (ℒ_Z g)_{βγ} + ∂_β (ℒ_Z g)_{αγ} - ∂_γ (ℒ_Z g)_{αβ} = 0` with `O₂(r⁻¹)` asymptotic flatness
   (`g_{0i} = O₂(r⁻²)`) to prove `∑_μ |∂_j ∂_k Z_end^μ| ≤ C (r⁻³ ‖Z_end‖₁ + r⁻² ‖∂Z_end‖₁)`.
2. **Radial Gronwall Bound & Unit-Frequency `𝔰𝔬(3)` Limit Generator `Ω_∞`
   (`endKillingVec4_asymptotic_so3_limit`, `endKilling_skew_freq_eq_one`)**:
   Integrates along radial rays to obtain `‖Z_end(y)‖ ≤ C r`, `‖∂Z_end(y)‖ ≤ C`,
   `|∂_j ∂_k Z_end^μ(y)| ≤ C / r²`, a unique constant skew-symmetric `3 × 3` matrix `Ω_∞`
   (`Ω_∞ᵀ = -Ω_∞`) with `|∂_k Z_end^{i+1}(y) - Ω_{∞, ik}| ≤ C / r`,
   `|Z_end^{i+1}(y) - (Ω_∞ y)_i| ≤ C (1 + log r)`, `|∂_k Z_end^0(y)| ≤ C / r²`, and
   `|Z_end^0(y)| ≤ C / r` (via `2π`-periodic orbit averaging). Effective `2π`-periodicity of `A.Φ`
   forces `expMatFin Ω_∞ (2π) = 1` and unit rotation frequency
   `Ω_{∞, 01}² + Ω_{∞, 02}² + Ω_{∞, 12}² = 1`.
3. **Global Outer `SO(3)` Bochner Linearization Chart (`asymptoticBochnerMap3`)**:
   Defines `Ψ_∞(y) = (2π)⁻¹ ∫_0^{2π} expMatFin Ω_∞ (-θ) *ᵥ φ_end(θ, y) dθ` on `{‖y‖ > R_boch}`,
   satisfying exact `S¹`-equivariance `Ψ_∞(φ_end(α, y)) = expMatFin Ω_∞ α *ᵥ Ψ_∞(y)`,
   `Ψ_∞(y) = y + O(log ‖y‖)`, and `DΨ_∞(y) = I₃ + O(‖y‖⁻¹)`. Consequently, in `SO(3)`-aligned
   outer coordinates `w = R_align *ᵥ Ψ_∞(y)`, the spatial `S¹`-action is exact planar rotation
   around the `w₃`-axis, `Axis₃` near infinity consists of the two smooth half-rays
   `{w₁ = w₂ = 0, w₃ > R_axis}` and `{w₁ = w₂ = 0, w₃ < -R_axis}`, and the metric retains
   `O₁(‖w‖⁻¹)` flatness with `O₁(‖w‖⁻²)` mixed `0i` decay once time is orbit-averaged.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Pulled-back Killing field and `2π`-periodic flow in the asymptotic end chart -/

/-- Inverse stationary end chart `Φ̂_end⁻¹(x₀, q) = (x₀ - τ_end(Φ_end⁻¹(q)), Φ_end⁻¹(q))`
mapping `stationaryCylinder4 S.Q_end` onto `stationaryCylinder4 (exteriorBall3 S.R_end)`. -/
def stationaryEndInv4 (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) (x : Vec4) : Vec4 :=
  let y := S.Φ_end_inv (spatialProj4 x)
  spacetimePoint4 (x 0 - S.τ_end y) y

/-- Pulled-back metric `g_end = (Φ̂_end)* g` on `stationaryCylinder4 (exteriorBall3 S.R_end)`. -/
def endMetric4 (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) : Sym2Field4 :=
  pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S.toExterior.g

/-- Pulled-back rotational Killing vector field `Z_end = (Φ̂_end)* A.Z` on
`stationaryCylinder4 (exteriorBall3 S.R_end)`. -/
def endKillingVec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (x_end : Vec4) : Vec4 :=
  let x := stationaryEndMap4 S.τ_end S.Φ_end x_end
  fderiv ℝ (stationaryEndInv4 S) x (A.Z x)

/-- Pulled-back `2π`-periodic Killing flow `Φ_end_flow θ = Φ̂_end⁻¹ ∘ A.Φ θ ∘ Φ̂_end`. -/
def endKillingFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ : ℝ) (x_end : Vec4) : Vec4 :=
  stationaryEndInv4 S (A.Φ θ (stationaryEndMap4 S.τ_end S.Φ_end x_end))

lemma contDiffOn_stationaryEndMap4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  rw [contDiffOn_pi]
  intro μ
  refine Fin.cases ?_ ?_ μ
  · have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) := (coordCLM4 0).contDiff.contDiffOn
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => S.τ_end (spatialProj4 z))
        (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      S.τ_end_smooth.comp contDiff_spatialProj4.contDiffOn fun _ hz => hz
    exact (h0.add hτ).congr fun _ _ => rfl
  · intro i
    exact ((S.Φ_end_smooth i).comp contDiff_spatialProj4.contDiffOn fun _ hz => hz).congr
      fun _ _ => rfl

lemma contDiffOn_stationaryEndInv4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stationaryEndInv4 S) (stationaryCylinder4 S.Q_end) := by
  have hΦinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.Φ_end_inv (spatialProj4 x))
      (stationaryCylinder4 S.Q_end) :=
    (contDiffOn_pi.mpr S.Φ_end_inv_smooth).comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
  rw [contDiffOn_pi]
  intro μ
  refine Fin.cases ?_ ?_ μ
  · have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 0)
        (stationaryCylinder4 S.Q_end) := (coordCLM4 0).contDiff.contDiffOn
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.τ_end (S.Φ_end_inv (spatialProj4 x)))
        (stationaryCylinder4 S.Q_end) :=
      S.τ_end_smooth.comp hΦinv fun _ hx => S.Φ_end_inv_maps hx
    exact (h0.sub hτ).congr fun _ _ => rfl
  · intro i
    exact ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hΦinv).congr
      fun _ _ => rfl

lemma mapsTo_stationaryEndMap4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    MapsTo (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) (stationaryCylinder4 S.Q_end) := by
  intro x hx
  change spatialProj4 (stationaryEndMap4 S.τ_end S.Φ_end x) ∈ S.Q_end
  unfold stationaryEndMap4
  rw [spatialProj4_spacetimePoint4]
  exact S.Φ_end_maps hx

lemma mapsTo_stationaryEndInv4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    MapsTo (stationaryEndInv4 S)
      (stationaryCylinder4 S.Q_end) (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  intro x hx
  change spatialProj4 (stationaryEndInv4 S x) ∈ exteriorBall3 S.R_end
  unfold stationaryEndInv4
  rw [spatialProj4_spacetimePoint4]
  exact S.Φ_end_inv_maps hx

lemma stationaryEndInv4_left_inv
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    stationaryEndInv4 S (stationaryEndMap4 S.τ_end S.Φ_end x_end) = x_end := by
  unfold stationaryEndInv4 stationaryEndMap4
  rw [spatialProj4_spacetimePoint4, S.Φ_end_left_inv _ hx]
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [spacetimePoint4]
  · intro i
    simp [spacetimePoint4, spatialProj4]

lemma stationaryEndMap4_right_inv
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Q_end) :
    stationaryEndMap4 S.τ_end S.Φ_end (stationaryEndInv4 S x) = x := by
  unfold stationaryEndInv4 stationaryEndMap4
  rw [spatialProj4_spacetimePoint4, S.Φ_end_right_inv _ hx]
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [spacetimePoint4]
  · intro i
    simp [spacetimePoint4, spatialProj4]

private lemma spatialProj4_stationaryFlow4_eq (s : ℝ) (x : Vec4) :
    spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
  ext i
  simp [spatialProj4, stationaryFlow4]

lemma stationaryEndMap4_stationaryFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) (s : ℝ) (x_end : Vec4) :
    stationaryEndMap4 S.τ_end S.Φ_end (stationaryFlow4 s x_end) =
      stationaryFlow4 s (stationaryEndMap4 S.τ_end S.Φ_end x_end) := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [stationaryEndMap4, stationaryFlow4, spacetimePoint4]
    ring
  · intro i
    simp [stationaryEndMap4, stationaryFlow4, spacetimePoint4]

lemma stationaryEndInv4_stationaryFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) (s : ℝ) (x : Vec4) :
    stationaryEndInv4 S (stationaryFlow4 s x) =
      stationaryFlow4 s (stationaryEndInv4 S x) := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [stationaryEndInv4, stationaryFlow4, spacetimePoint4]
    ring
  · intro i
    simp [stationaryEndInv4, stationaryFlow4, spacetimePoint4]

/-- Spatial projection `φ₃(θ, q) = spatialProj4 (A.Φ θ (0, q))` of the global `2π`-periodic
exterior rotational flow `A.Φ` onto `S.toExterior.Q`. -/
def exteriorSpatialFlow3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ : ℝ) (q : Vec3) : Vec3 :=
  spatialProj4 (A.Φ θ (spacetimePoint4 0 q))

lemma spatialProj4_flow_eq_exteriorSpatialFlow3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ : ℝ) {x : Vec4}
    (hx : x ∈ S.toExterior.exteriorDomain) :
    spatialProj4 (A.Φ θ x) = exteriorSpatialFlow3 S A θ (spatialProj4 x) := by
  have hx_eq : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
    ext μ
    refine Fin.cases ?_ ?_ μ
    · simp [stationaryFlow4, spacetimePoint4]
    · intro i
      simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have h0_mem : spacetimePoint4 0 (spatialProj4 x) ∈ S.toExterior.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 (spatialProj4 x)).mpr hx
  conv_lhs => rw [hx_eq]
  rw [A.periodic_flow.flow_stationary θ (x 0) _ h0_mem, spatialProj4_stationaryFlow4_eq]
  rfl

lemma exteriorSpatialFlow3_maps
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ : ℝ) {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    exteriorSpatialFlow3 S A θ q ∈ S.toExterior.Q :=
  A.periodic_flow.flow_maps θ (spacetimePoint4 0 q)
    ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq)

lemma exteriorSpatialFlow3_zero
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    exteriorSpatialFlow3 S A 0 q = q := by
  unfold exteriorSpatialFlow3
  rw [A.periodic_flow.flow_zero _
    ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq),
    spatialProj4_spacetimePoint4]

lemma exteriorSpatialFlow3_add
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ₁ θ₂ : ℝ) {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    exteriorSpatialFlow3 S A (θ₁ + θ₂) q =
      exteriorSpatialFlow3 S A θ₁ (exteriorSpatialFlow3 S A θ₂ q) := by
  have hx0 : spacetimePoint4 0 q ∈ S.toExterior.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq
  unfold exteriorSpatialFlow3
  rw [A.periodic_flow.flow_add θ₁ θ₂ _ hx0,
      spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ₁ (A.periodic_flow.flow_maps θ₂ _ hx0)]
  rfl

lemma exteriorSpatialFlow3_period
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    exteriorSpatialFlow3 S A (2 * Real.pi) q = q := by
  unfold exteriorSpatialFlow3
  rw [A.periodic_flow.flow_period _
    ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq),
    spatialProj4_spacetimePoint4]

lemma contDiffOn_exteriorSpatialFlow3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => exteriorSpatialFlow3 S A p.1 p.2)
      (Set.univ ×ˢ S.toExterior.Q) := by
  have hΦ_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => A.Φ p.1 p.2)
      (Set.univ ×ˢ S.toExterior.exteriorDomain) :=
    contDiffOn_pi.mpr A.periodic_flow.flow_smooth
  have hlift : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) := by
    refine contDiff_fst.prodMk (contDiff_pi.mpr fun μ => ?_)
    refine Fin.cases contDiff_const (fun i => ?_) μ
    exact ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact (contDiff_spatialProj4.contDiffOn (s := S.toExterior.exteriorDomain)).comp
    (hΦ_pi.comp hlift.contDiffOn fun p hp =>
      ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 p.2).mpr hp.2⟩)
    (fun p hp => A.periodic_flow.flow_maps p.1 (spacetimePoint4 0 p.2)
      ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 p.2).mpr hp.2))

/-- Closed outer end-chart image `S.Φ_end '' {y | R₁ ≤ ‖y‖}` is relatively closed in
`S.toExterior.Q` whenever `asymptoticSchurRadius S ≤ R₁`: any sequence `S.Φ_end y_n → q_* ∈ Q` with
`R₁ ≤ ‖y_n‖` has uniform inverse-chart derivative `‖D(S.Φ_end_inv)‖ ≤ L_*` near `q_*` by
`asymptotic_end_schur_coercive4`, so open-closed continuation along the straight segment `[q_n, q_*]`
keeps `σ(t)` inside `S.Q_end` and bounds `‖S.Φ_end_inv q_*‖ ≥ R₁`. -/
lemma mem_endOuterClosed_of_tendsto4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {R₁ : ℝ} (hR₁ : asymptoticSchurRadius S ≤ R₁)
    {y_seq : ℕ → Vec3} (hy_ge : ∀ n : ℕ, R₁ ≤ euclidNorm3 (y_seq n))
    {q_star : Vec3} (hq_star : q_star ∈ S.toExterior.Q)
    (htend : Tendsto (fun n => S.Φ_end (y_seq n)) atTop (nhds q_star)) :
    q_star ∈ S.Q_end ∧ R₁ ≤ euclidNorm3 (S.Φ_end_inv q_star) := by
  let S₀ := S.toExterior
  have hR_spd_gt : S.R_end < asymptoticSchurRadius S := asymptoticSchurRadius_gt_R_end S
  have hR₁_gt_end : S.R_end < R₁ := lt_of_lt_of_le hR_spd_gt hR₁
  have hR₁_pos : 0 < R₁ := lt_trans S.R_end_pos hR₁_gt_end
  have hy_in_end : ∀ n : ℕ, y_seq n ∈ exteriorBall3 S.R_end := fun n => by
    change S.R_end ^ 2 < euclidNormSq3 (y_seq n)
    have h1 : S.R_end < euclidNorm3 (y_seq n) := lt_of_lt_of_le hR₁_gt_end (hy_ge n)
    have h2 : (euclidNorm3 (y_seq n)) ^ 2 = euclidNormSq3 (y_seq n) := sq_euclidNorm3 _
    nlinarith [S.R_end_pos]
  -- Choose a compact Euclidean 3-ball `euclidClosedBall3 q_star δ_star ⊆ S₀.Q` around `q_star`.
  obtain ⟨r_Q, hr_Q_pos, hBr_Q⟩ := exists_euclidBall3_subset_of_isOpen S₀.isOpen_Q hq_star
  let δ_star : ℝ := r_Q / 2
  have hδ_pos : 0 < δ_star := half_pos hr_Q_pos
  have hCB_sub_Q : euclidClosedBall3 q_star δ_star ⊆ S₀.Q :=
    (euclidClosedBall3_subset_euclidBall3 q_star (le_of_lt hδ_pos) (half_lt_self hr_Q_pos)).trans
      hBr_Q
  have hCB_compact : IsCompact (euclidClosedBall3 q_star δ_star) :=
    isCompact_euclidClosedBall3 q_star (le_of_lt hδ_pos)
  -- Bound `∑_{μ,ν} |S₀.g(0, q) μ ν|` on compact `euclidClosedBall3 q_star δ_star`.
  let g_sum : Vec3 → ℝ := fun q => ∑ μ : Fin 4, ∑ ν : Fin 4, |S₀.g (spacetimePoint4 0 q) μ ν|
  have hg_sum_cont : ContinuousOn g_sum (euclidClosedBall3 q_star δ_star) := by
    refine continuousOn_finsetSum Finset.univ fun μ _ =>
      continuousOn_finsetSum Finset.univ fun ν _ => ?_
    have hlift0 : Continuous (fun q : Vec3 => spacetimePoint4 0 q) := by
      refine continuous_pi fun α => Fin.cases continuous_const (fun i => continuous_apply i) α
    have hg_cd := (S₀.vacuum.smooth μ ν).continuousOn
    exact (hg_cd.comp hlift0.continuousOn fun q hq =>
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Ω₃ 0 q).mpr (S₀.Q_sub_Ω₃ (hCB_sub_Q hq))).abs
  obtain ⟨q_gm, hq_gm_mem, hq_gm_max⟩ := hCB_compact.exists_isMaxOn
    ⟨q_star, by change euclidNormSq3 (q_star - q_star) ≤ δ_star ^ 2; unfold euclidNormSq3; simp; positivity⟩
    hg_sum_cont
  let M_g : ℝ := max 1 (g_sum q_gm)
  have hM_g_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_entry_le : ∀ q ∈ euclidClosedBall3 q_star δ_star, ∀ μ ν : Fin 4,
      |S₀.g (spacetimePoint4 0 q) μ ν| ≤ M_g := by
    intro q hq μ ν
    have h1 : |S₀.g (spacetimePoint4 0 q) μ ν| ≤ g_sum q := by
      dsimp [g_sum]
      have ha : |S₀.g (spacetimePoint4 0 q) μ ν| ≤
          ∑ b : Fin 4, |S₀.g (spacetimePoint4 0 q) μ b| :=
        Finset.single_le_sum (f := fun b : Fin 4 => |S₀.g (spacetimePoint4 0 q) μ b|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
      have hb : (∑ b : Fin 4, |S₀.g (spacetimePoint4 0 q) μ b|) ≤
          ∑ a : Fin 4, ∑ b : Fin 4, |S₀.g (spacetimePoint4 0 q) a b| :=
        Finset.single_le_sum
          (f := fun a : Fin 4 => ∑ b : Fin 4, |S₀.g (spacetimePoint4 0 q) a b|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
      exact le_trans ha hb
    exact le_trans h1 (le_trans (hq_gm_max hq) (le_max_right _ _))
  -- Derivative bound `‖fderiv ℝ S.Φ_end_inv q w‖ ≤ L_star * ‖w‖` wherever `q ∈ CB ∩ S.Q_end` and `‖Φ_end_inv q‖ ≥ R_spd`.
  let L_star : ℝ := Real.sqrt (18 * M_g + 36 * M_g ^ 2) + 1
  have hL_pos : 0 < L_star := by positivity
  have hΦinv_deriv_le :
      ∀ q ∈ euclidClosedBall3 q_star δ_star, q ∈ S.Q_end →
        asymptoticSchurRadius S ≤ euclidNorm3 (S.Φ_end_inv q) →
        ∀ w : Vec3, euclidNorm3 (fderiv ℝ S.Φ_end_inv q w) ≤ L_star * euclidNorm3 w := by
    intro q hq_cb hq_end hr_spd w
    let y : Vec3 := S.Φ_end_inv q
    have hy_mem : y ∈ exteriorBall3 S.R_end := S.Φ_end_inv_maps hq_end
    let x_end : Vec4 := spacetimePoint4 (-S.τ_end y) y
    have hsp_xend : spatialProj4 x_end = y := spatialProj4_spacetimePoint4 _ _
    have hxend_mem : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
      change spatialProj4 x_end ∈ exteriorBall3 S.R_end; rwa [hsp_xend]
    have hΨ_xend : stationaryEndMap4 S.τ_end S.Φ_end x_end = spacetimePoint4 0 q := by
      unfold stationaryEndMap4
      rw [hsp_xend, S.Φ_end_right_inv q hq_end]
      ext μ; refine Fin.cases ?_ ?_ μ <;> simp [x_end, spacetimePoint4]
    have hr_xend : asymptoticSchurRadius S ≤ euclidNorm3 (spatialProj4 x_end) := by
      rwa [hsp_xend]
    obtain ⟨h00_le, hcoerc⟩ := asymptotic_end_schur_coercive4 S hr_xend
    let v_y : Vec3 := fderiv ℝ S.Φ_end_inv q w
    let v_0 : ℝ := -(fderiv ℝ S.τ_end y v_y)
    let V : Vec4 := spacetimePoint4 v_0 v_y
    have hsp_V : spatialProj4 V = v_y := spatialProj4_spacetimePoint4 _ _
    -- Verify `(jacobianMat4 Ψ_end x_end) *ᵥ V = spacetimePoint4 0 w` via curve derivative at `t = 0`.
    let γ_q : ℝ → Vec3 := fun t => q + t • w
    let γ_x : ℝ → Vec4 := fun t => spacetimePoint4 0 (γ_q t)
    let γ_end : ℝ → Vec4 := fun t => stationaryEndInv4 S (γ_x t)
    have hγq_hd : HasDerivAt γ_q w 0 := by
      have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, (γ_q t i) • (Pi.single i (1 : ℝ) : Vec3))
          (∑ i : Fin 3, (w i) • (Pi.single i (1 : ℝ) : Vec3)) 0 :=
        HasDerivAt.fun_sum fun i _ => by
          have h1 : HasDerivAt (fun t : ℝ => q i + t * w i) (w i) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (q i)
          exact h1.smul_const _
      have hf : (fun t : ℝ => ∑ i : Fin 3, (γ_q t i) • (Pi.single i (1 : ℝ) : Vec3)) = γ_q := by
        ext t j; simp [Pi.single_apply]
      have hw : (∑ i : Fin 3, (w i) • (Pi.single i (1 : ℝ) : Vec3)) = w := by
        ext j; simp [Pi.single_apply]
      rwa [hf, hw] at hsum
    have hΦinv_d : DifferentiableAt ℝ S.Φ_end_inv q :=
      ((((contDiffOn_pi.mpr S.Φ_end_inv_smooth).contDiffAt (S.Q_end_open.mem_nhds hq_end)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hy_hd : HasDerivAt (fun t => S.Φ_end_inv (γ_q t)) v_y 0 := by
      have hq0 : γ_q 0 = q := by simp [γ_q]
      have hd' : HasFDerivAt S.Φ_end_inv (fderiv ℝ S.Φ_end_inv q) (γ_q 0) := by
        rw [hq0]; exact hΦinv_d.hasFDerivAt
      exact hd'.comp_hasDerivAt 0 hγq_hd
    have hτ_d : DifferentiableAt ℝ S.τ_end y :=
      (((S.τ_end_smooth.contDiffAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy_mem)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hγend_coord_hd : ∀ μ : Fin 4, HasDerivAt (fun t => γ_end t μ) (V μ) 0 := by
      intro μ
      refine Fin.cases ?_ ?_ μ
      · have hfn : (fun t => γ_end t 0) = fun t => -S.τ_end (S.Φ_end_inv (γ_q t)) := by
          ext t
          change (0 : ℝ) - S.τ_end (S.Φ_end_inv (γ_q t)) = -S.τ_end (S.Φ_end_inv (γ_q t))
          exact zero_sub _
        rw [hfn]
        have hy0 : S.Φ_end_inv (γ_q 0) = y := by simp [γ_q, y]
        have hτ_f : HasFDerivAt S.τ_end (fderiv ℝ S.τ_end y) (S.Φ_end_inv (γ_q 0)) := by
          rw [hy0]; exact hτ_d.hasFDerivAt
        have hd_neg : HasDerivAt (fun t => -S.τ_end (S.Φ_end_inv (γ_q t)))
            (-(fderiv ℝ S.τ_end y v_y)) 0 :=
          (hτ_f.comp_hasDerivAt 0 hy_hd).neg
        simpa only [V, v_0, spacetimePoint4, Fin.cases_zero] using hd_neg
      · intro i
        have hfn : (fun t => γ_end t i.succ) = fun t => S.Φ_end_inv (γ_q t) i := by
          ext t; rfl
        rw [hfn]
        let clm_i : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
        have hd_i : HasDerivAt (fun t => S.Φ_end_inv (γ_q t) i) (v_y i) 0 :=
          clm_i.hasFDerivAt.comp_hasDerivAt 0 hy_hd
        simpa only [V, spacetimePoint4, Fin.cases_succ] using hd_i
    have hγend_hd : HasDerivAt γ_end V 0 := by
      have hsum : HasDerivAt (fun t : ℝ => ∑ μ : Fin 4, (γ_end t μ) • basisVec4 μ)
          (∑ μ : Fin 4, (V μ) • basisVec4 μ) 0 :=
        HasDerivAt.fun_sum fun μ _ => (hγend_coord_hd μ).smul_const (basisVec4 μ)
      have hf : (fun t : ℝ => ∑ μ : Fin 4, (γ_end t μ) • basisVec4 μ) = γ_end := by
        ext t ν; simp [Finset.sum_apply, basisVec4_apply]
      have hw' : (∑ μ : Fin 4, (V μ) • basisVec4 μ) = V := by
        ext ν; simp [Finset.sum_apply, basisVec4_apply]
      rwa [hf, hw'] at hsum
    have hγend_0 : γ_end 0 = x_end := by
      ext μ; refine Fin.cases ?_ ?_ μ <;>
        simp [γ_end, stationaryEndInv4, γ_x, γ_q, x_end, y]
    have hΨ_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end :=
      ((((contDiffOn_stationaryEndMap4 S).contDiffAt
        ((isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)).mem_nhds hxend_mem)).of_le
          (by simp)).differentiableAt one_ne_zero)
    have hev_id : (fun t => stationaryEndMap4 S.τ_end S.Φ_end (γ_end t)) =ᶠ[nhds 0] γ_x := by
      have hγq_cont : ContinuousAt γ_q 0 := hγq_hd.continuousAt
      have hq0 : γ_q 0 = q := by simp [γ_q]
      filter_upwards [hγq_cont.preimage_mem_nhds (by rw [hq0]; exact S.Q_end_open.mem_nhds hq_end)]
        with t ht
      exact stationaryEndMap4_right_inv S ((mem_stationaryCylinder4_spacetimePoint4 S.Q_end 0 _).mpr ht)
    have hγx_hd : ∀ k : Fin 4, HasDerivAt (fun t => γ_x t k) ((spacetimePoint4 0 w) k) 0 := by
      intro k
      refine Fin.cases ?_ ?_ k
      · simp [γ_x, spacetimePoint4]; exact hasDerivAt_const 0 0
      · intro i
        have h1 : HasDerivAt (fun t : ℝ => q i + t * w i) (w i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (q i)
        simpa [γ_x, γ_q, spacetimePoint4] using h1
    have hJ_V : (fun k : Fin 4 =>
        ∑ a : Fin 4, jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end k a * V a) =
        spacetimePoint4 0 w := by
      ext k
      have h1 : HasFDerivAt (fun z => stationaryEndMap4 S.τ_end S.Φ_end z k)
          ((coordCLM4 k).comp (fderiv ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end)) (γ_end 0) := by
        rw [hγend_0]; exact (coordCLM4 k).hasFDerivAt.comp x_end hΨ_d.hasFDerivAt
      have hd1 := h1.comp_hasDerivAt 0 hγend_hd
      have hd2 := (hγx_hd k).congr_of_eventuallyEq (hev_id.mono fun t ht => congr_fun ht k)
      rw [← hd1.unique hd2]
      dsimp only [ContinuousLinearMap.comp_apply, coordCLM4_apply]
      have hlin : fderiv ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end V =
          ∑ a : Fin 4, (V a) • fderiv ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end (basisVec4 a) := by
        conv_lhs => rw [vec4_eq_sum_basisVec4 V]
        simp [map_sum, map_smul]
      rw [hlin]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [jacobianMat4_eq_fderiv_apply hΨ_d k a, mul_comm]
    have hJ_e0 : (fun k : Fin 4 =>
        ∑ a : Fin 4, jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end k a * basisVec4 0 a) =
        basisVec4 0 := by
      ext k
      simp only [basisVec4_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [jacobianMat4_eq_fderiv_apply hΨ_d k 0]
      have hray : HasDerivAt (fun t : ℝ => x_end + t • basisVec4 0) (basisVec4 0) 0 :=
        hasDerivAt_shift_basisVec4 x_end 0 0
      have hx0 : x_end + (0 : ℝ) • basisVec4 0 = x_end := by simp
      have hsp_t : ∀ t : ℝ, spatialProj4 (x_end + t • basisVec4 0) = y := by
        intro t; ext i; simp [x_end, spatialProj4, spacetimePoint4, basisVec4_apply]
      refine Fin.cases ?_ ?_ k
      · have h1 : HasFDerivAt (fun z => stationaryEndMap4 S.τ_end S.Φ_end z 0)
            ((coordCLM4 0).comp (fderiv ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end))
            (x_end + (0 : ℝ) • basisVec4 0) := by
          rw [hx0]; exact (coordCLM4 0).hasFDerivAt.comp x_end hΨ_d.hasFDerivAt
        have hd1 := h1.comp_hasDerivAt 0 hray
        have hfn : ((fun z => stationaryEndMap4 S.τ_end S.Φ_end z 0) ∘
            fun t : ℝ => x_end + t • basisVec4 0) =
            fun t : ℝ => (x_end 0 + S.τ_end y) + t := by
          ext t; dsimp only [Function.comp_def]; unfold stationaryEndMap4; rw [hsp_t t]
          simp [spacetimePoint4, basisVec4_apply]; ring
        have hd2 : HasDerivAt (fun t : ℝ => (x_end 0 + S.τ_end y) + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x_end 0 + S.τ_end y)
        rw [hfn] at hd1
        simpa [basisVec4_apply] using hd1.unique hd2
      · intro i
        have h1 : HasFDerivAt (fun z => stationaryEndMap4 S.τ_end S.Φ_end z i.succ)
            ((coordCLM4 i.succ).comp (fderiv ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end))
            (x_end + (0 : ℝ) • basisVec4 0) := by
          rw [hx0]; exact (coordCLM4 i.succ).hasFDerivAt.comp x_end hΨ_d.hasFDerivAt
        have hd1 := h1.comp_hasDerivAt 0 hray
        have hfn : ((fun z => stationaryEndMap4 S.τ_end S.Φ_end z i.succ) ∘
            fun t : ℝ => x_end + t • basisVec4 0) =
            fun _ : ℝ => S.Φ_end y i := by
          ext t; dsimp only [Function.comp_def]; unfold stationaryEndMap4; rw [hsp_t t]; rfl
        have hd2 : HasDerivAt (fun _ : ℝ => S.Φ_end y i) 0 0 := hasDerivAt_const (0 : ℝ) (S.Φ_end y i)
        rw [hfn] at hd1
        simpa [basisVec4_apply, Fin.succ_ne_zero] using hd1.unique hd2
    have hquad_le : quadForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end) V ≤
        9 * M_g * euclidNormSq3 w := by
      rw [quadForm4_pullbackSym2_4, hΨ_xend, hJ_V]
      unfold quadForm4 bilinForm4
      have hcoord_le : ∀ i : Fin 3, |w i| ≤ euclidNorm3 w := fun i => by
        have hsq_i : (w i) ^ 2 ≤ euclidNormSq3 w := by
          unfold euclidNormSq3
          exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_i
      have hterm : ∀ i j : Fin 3,
          S₀.g (spacetimePoint4 0 q) i.succ j.succ * w i * w j ≤ M_g * euclidNormSq3 w := by
        intro i j
        have habs : |S₀.g (spacetimePoint4 0 q) i.succ j.succ * w i * w j| ≤
            M_g * (euclidNorm3 w) ^ 2 := by
          rw [abs_mul, abs_mul]
          calc |S₀.g (spacetimePoint4 0 q) i.succ j.succ| * |w i| * |w j|
              ≤ M_g * euclidNorm3 w * euclidNorm3 w := by
                have h1 : |S₀.g (spacetimePoint4 0 q) i.succ j.succ| * |w i| ≤ M_g * euclidNorm3 w :=
                  mul_le_mul (hg_entry_le q hq_cb i.succ j.succ) (hcoord_le i) (abs_nonneg _)
                    (le_of_lt hM_g_pos)
                exact mul_le_mul h1 (hcoord_le j) (abs_nonneg _)
                  (mul_nonneg (le_of_lt hM_g_pos) (euclidNorm3_nonneg w))
            _ = M_g * (euclidNorm3 w) ^ 2 := by ring
        rw [sq_euclidNorm3] at habs
        exact le_trans (le_abs_self _) habs
      have hsum_eq :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            spacetimePoint4 0 w μ * S₀.g (spacetimePoint4 0 q) μ ν * spacetimePoint4 0 w ν) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            S₀.g (spacetimePoint4 0 q) i.succ j.succ * w i * w j := by
        have h0 : spacetimePoint4 0 w 0 = 0 := rfl
        have h1 : spacetimePoint4 0 w 1 = w 0 := rfl
        have h2 : spacetimePoint4 0 w 2 = w 1 := rfl
        have h3 : spacetimePoint4 0 w 3 = w 2 := rfl
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, h0, h1, h2, h3]
        change (0 : ℝ) * S₀.g (spacetimePoint4 0 q) 0 0 * 0 +
            0 * S₀.g (spacetimePoint4 0 q) 0 1 * w 0 +
            0 * S₀.g (spacetimePoint4 0 q) 0 2 * w 1 +
            0 * S₀.g (spacetimePoint4 0 q) 0 3 * w 2 +
          (w 0 * S₀.g (spacetimePoint4 0 q) 1 0 * 0 +
            w 0 * S₀.g (spacetimePoint4 0 q) 1 1 * w 0 +
            w 0 * S₀.g (spacetimePoint4 0 q) 1 2 * w 1 +
            w 0 * S₀.g (spacetimePoint4 0 q) 1 3 * w 2) +
          (w 1 * S₀.g (spacetimePoint4 0 q) 2 0 * 0 +
            w 1 * S₀.g (spacetimePoint4 0 q) 2 1 * w 0 +
            w 1 * S₀.g (spacetimePoint4 0 q) 2 2 * w 1 +
            w 1 * S₀.g (spacetimePoint4 0 q) 2 3 * w 2) +
          (w 2 * S₀.g (spacetimePoint4 0 q) 3 0 * 0 +
            w 2 * S₀.g (spacetimePoint4 0 q) 3 1 * w 0 +
            w 2 * S₀.g (spacetimePoint4 0 q) 3 2 * w 1 +
            w 2 * S₀.g (spacetimePoint4 0 q) 3 3 * w 2) =
          S₀.g (spacetimePoint4 0 q) 1 1 * w 0 * w 0 +
            S₀.g (spacetimePoint4 0 q) 1 2 * w 0 * w 1 +
            S₀.g (spacetimePoint4 0 q) 1 3 * w 0 * w 2 +
          (S₀.g (spacetimePoint4 0 q) 2 1 * w 1 * w 0 +
            S₀.g (spacetimePoint4 0 q) 2 2 * w 1 * w 1 +
            S₀.g (spacetimePoint4 0 q) 2 3 * w 1 * w 2) +
          (S₀.g (spacetimePoint4 0 q) 3 1 * w 2 * w 0 +
            S₀.g (spacetimePoint4 0 q) 3 2 * w 2 * w 1 +
            S₀.g (spacetimePoint4 0 q) 3 3 * w 2 * w 2)
        ring
      change (∑ μ : Fin 4, ∑ ν : Fin 4,
          spacetimePoint4 0 w μ * S₀.g (spacetimePoint4 0 q) μ ν * spacetimePoint4 0 w ν) ≤
        9 * M_g * euclidNormSq3 w
      rw [hsum_eq]
      simp only [Fin.sum_univ_three]
      linarith [hterm 0 0, hterm 0 1, hterm 0 2, hterm 1 0, hterm 1 1, hterm 1 2,
                hterm 2 0, hterm 2 1, hterm 2 2]
    have hbilin_le :
        -(bilinForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end)
            (basisVec4 0) V) ^ 2 /
          (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end 0 0) ≤
        18 * M_g ^ 2 * euclidNormSq3 w := by
      have hg00_neg : pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end 0 0 < 0 := by
        linarith
      have habs_b :
          |bilinForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end)
            (basisVec4 0) V| ≤ 3 * M_g * euclidNorm3 w := by
        rw [bilinForm4_pullbackSym2_4, hΨ_xend, hJ_e0, hJ_V]
        have hcoord_le : ∀ i : Fin 3, |w i| ≤ euclidNorm3 w := fun i => by
          have hsq_i : (w i) ^ 2 ≤ euclidNormSq3 w := by
            unfold euclidNormSq3
            exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_i
        have ht : ∀ i : Fin 3,
            |S₀.g (spacetimePoint4 0 q) 0 i.succ * w i| ≤ M_g * euclidNorm3 w := fun i => by
          rw [abs_mul]
          exact mul_le_mul (hg_entry_le q hq_cb 0 i.succ) (hcoord_le i) (abs_nonneg _)
            (le_of_lt hM_g_pos)
        have hb_eq :
            bilinForm4 (S₀.g (spacetimePoint4 0 q)) (basisVec4 0) (spacetimePoint4 0 w) =
            S₀.g (spacetimePoint4 0 q) 0 (0 : Fin 3).succ * w 0 +
            S₀.g (spacetimePoint4 0 q) 0 (1 : Fin 3).succ * w 1 +
            S₀.g (spacetimePoint4 0 q) 0 (2 : Fin 3).succ * w 2 := by
          unfold bilinForm4
          have h0 : spacetimePoint4 0 w 0 = 0 := rfl
          have h1 : spacetimePoint4 0 w 1 = w 0 := rfl
          have h2 : spacetimePoint4 0 w 2 = w 1 := rfl
          have h3 : spacetimePoint4 0 w 3 = w 2 := rfl
          simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
            one_mul, zero_mul, add_zero, h0, h1, h2, h3]
          change S₀.g (spacetimePoint4 0 q) 0 0 * 0 +
              S₀.g (spacetimePoint4 0 q) 0 1 * w 0 +
              S₀.g (spacetimePoint4 0 q) 0 2 * w 1 +
              S₀.g (spacetimePoint4 0 q) 0 3 * w 2 =
            S₀.g (spacetimePoint4 0 q) 0 1 * w 0 +
              S₀.g (spacetimePoint4 0 q) 0 2 * w 1 +
              S₀.g (spacetimePoint4 0 q) 0 3 * w 2
          ring
        rw [hb_eq]
        have htri1 := abs_add_le
          (S₀.g (spacetimePoint4 0 q) 0 (0 : Fin 3).succ * w 0 +
            S₀.g (spacetimePoint4 0 q) 0 (1 : Fin 3).succ * w 1)
          (S₀.g (spacetimePoint4 0 q) 0 (2 : Fin 3).succ * w 2)
        have htri2 := abs_add_le
          (S₀.g (spacetimePoint4 0 q) 0 (0 : Fin 3).succ * w 0)
          (S₀.g (spacetimePoint4 0 q) 0 (1 : Fin 3).succ * w 1)
        linarith [ht 0, ht 1, ht 2, htri1, htri2]
      have hsq_b :
          (bilinForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end)
            (basisVec4 0) V) ^ 2 ≤ 9 * M_g ^ 2 * euclidNormSq3 w := by
        rw [← sq_abs, ← sq_euclidNorm3]
        have hnn : 0 ≤ 3 * M_g * euclidNorm3 w := mul_nonneg (by positivity) (euclidNorm3_nonneg w)
        nlinarith [abs_nonneg
          (bilinForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end) (basisVec4 0) V)]
      have hneg_g00 : (1 / 2 : ℝ) ≤
          -(pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end 0 0) := by
        dsimp only [S₀]; linarith
      have hsq_nn : 0 ≤ 9 * M_g ^ 2 * euclidNormSq3 w :=
        mul_nonneg (by positivity) (euclidNormSq3_nonneg w)
      rw [neg_div, ← div_neg]
      calc (bilinForm4 (pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end)
              (basisVec4 0) V) ^ 2 /
            -(pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S₀.g x_end 0 0)
          ≤ (9 * M_g ^ 2 * euclidNormSq3 w) / (1 / 2 : ℝ) :=
            div_le_div₀ hsq_nn hsq_b (by norm_num) hneg_g00
        _ = 18 * M_g ^ 2 * euclidNormSq3 w := by ring
    have hv_sq : euclidNormSq3 v_y ≤ (18 * M_g + 36 * M_g ^ 2) * euclidNormSq3 w := by
      have hc := hcoerc V
      rw [hsp_V] at hc
      dsimp only [S₀] at hquad_le hbilin_le
      rw [neg_div] at hbilin_le
      linarith
    have hv_le : euclidNorm3 v_y ≤ Real.sqrt (18 * M_g + 36 * M_g ^ 2) * euclidNorm3 w := by
      unfold euclidNorm3
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hv_sq
    nlinarith [euclidNorm3_nonneg w]
  -- Pick `n₀` with `‖S.Φ_end (y_seq n₀) - q_star‖ < min (δ_star / 2) (1 / (2 * L_star))`.
  let r_hit : ℝ := min (δ_star / 2) (1 / (2 * L_star))
  have hr_hit_pos : 0 < r_hit := lt_min (half_pos hδ_pos) (by positivity)
  have hev_ball : ∀ᶠ n in atTop, S.Φ_end (y_seq n) ∈ euclidBall3 q_star r_hit :=
    htend.eventually ((isOpen_euclidBall3 q_star r_hit).mem_nhds
      (mem_euclidBall3_self q_star hr_hit_pos))
  obtain ⟨n₀, hn₀_ball⟩ := hev_ball.exists
  let q₀ : Vec3 := S.Φ_end (y_seq n₀)
  have hq₀_dist : euclidNorm3 (q_star - q₀) < r_hit := by
    have h1 : euclidNorm3 (q₀ - q_star) < r_hit :=
      (euclidNorm3_sub_lt_iff_mem_euclidBall3 hr_hit_pos).mpr hn₀_ball
    have hneg : q_star - q₀ = -(q₀ - q_star) := by abel
    rwa [hneg, euclidNorm3_neg3]
  -- Case split on whether `euclidNorm3 (y_seq n₀) ≤ R₁ + 2` or `R₁ + 2 < euclidNorm3 (y_seq n₀)`:
  -- Better: if `∀ᶠ n in atTop, R₁ + 2 < euclidNorm3 (y_seq n)`, pick such an `n₀`; otherwise a subsequence lies in compact `closedShell3 R₁ (R₁ + 2)`!
  by_cases hev_far : ∀ᶠ n in atTop, R₁ + 2 < euclidNorm3 (y_seq n)
  · obtain ⟨n₁, hn₁_ball, hn₁_far⟩ := (hev_ball.and hev_far).exists
    let q₁ : Vec3 := S.Φ_end (y_seq n₁)
    have hq₁_dist : euclidNorm3 (q_star - q₁) < r_hit := by
      have h1 : euclidNorm3 (q₁ - q_star) < r_hit :=
        (euclidNorm3_sub_lt_iff_mem_euclidBall3 hr_hit_pos).mpr hn₁_ball
      have hneg : q_star - q₁ = -(q₁ - q_star) := by abel
      rwa [hneg, euclidNorm3_neg3]
    let σ : ℝ → Vec3 := fun t => q₁ + t • (q_star - q₁)
    have hσ_in_cb : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ euclidClosedBall3 q_star δ_star := by
      intro t ht
      change euclidNormSq3 (σ t - q_star) ≤ δ_star ^ 2
      have hsub : σ t - q_star = (1 - t) • (q₁ - q_star) := by
        ext i
        change (q₁ i + t * (q_star i - q₁ i)) - q_star i = (1 - t) * (q₁ i - q_star i)
        ring
      rw [hsub, euclidNormSq3_smul]
      have ht1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hlt : euclidNormSq3 (q₁ - q_star) < r_hit ^ 2 := hn₁_ball
      have hr_le : r_hit ≤ δ_star / 2 := min_le_left _ _
      nlinarith [euclidNormSq3_nonneg (q₁ - q_star)]
    -- Continuation set `J` along `[0, 1]`:
    let J : Set ℝ :=
      {T ∈ Icc (0 : ℝ) 1 |
        ∀ t ∈ Icc (0 : ℝ) T,
          σ t ∈ S.Q_end ∧ euclidNorm3 (S.Φ_end_inv (σ t) - y_seq n₁) ≤ 1 / 2}
    have h0_J : (0 : ℝ) ∈ J := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun t ht => ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have hσ0 : σ 0 = q₁ := by
        change q₁ + (0 : ℝ) • (q_star - q₁) = q₁
        rw [zero_smul, add_zero]
      rw [hσ0, S.Φ_end_left_inv (y_seq n₁) (hy_in_end n₁)]
      refine ⟨S.Φ_end_maps (hy_in_end n₁), ?_⟩
      have h0 : euclidNorm3 (y_seq n₁ - y_seq n₁) = 0 := by
        unfold euclidNorm3 euclidNormSq3; simp
      linarith
    -- Every `t` along an interval in `S.Q_end` with `‖Φ_end_inv (σ t) - y_seq n₁‖ ≤ 1` actually has `≤ L_star * r_hit ≤ 1 / 2`!
    have hmvt_bound : ∀ T ∈ Icc (0 : ℝ) 1,
        (∀ t ∈ Icc (0 : ℝ) T, σ t ∈ S.Q_end ∧ R₁ ≤ euclidNorm3 (S.Φ_end_inv (σ t))) →
        ∀ t ∈ Icc (0 : ℝ) T, euclidNorm3 (S.Φ_end_inv (σ t) - y_seq n₁) ≤ 1 / 2 := by
      intro T hT hseg t ht
      -- Coordinatewise or norm FTC bound along `s ∈ [0, t]`:
      let γ : ℝ → Vec3 := fun s => S.Φ_end_inv (σ s)
      have hγ0 : γ 0 = y_seq n₁ := by
        change S.Φ_end_inv (q₁ + (0 : ℝ) • (q_star - q₁)) = y_seq n₁
        rw [zero_smul, add_zero]
        exact S.Φ_end_left_inv (y_seq n₁) (hy_in_end n₁)
      have hσ_hd : ∀ s : ℝ, HasDerivAt σ (q_star - q₁) s := fun s => by
        have hsum : HasDerivAt (fun τ : ℝ => ∑ i : Fin 3, (σ τ i) • (Pi.single i (1 : ℝ) : Vec3))
            (∑ i : Fin 3, ((q_star - q₁) i) • (Pi.single i (1 : ℝ) : Vec3)) s :=
          HasDerivAt.fun_sum fun i _ => by
            have h1 : HasDerivAt (fun τ : ℝ => q₁ i + τ * (q_star i - q₁ i))
                (q_star i - q₁ i) s := by
              simpa using ((hasDerivAt_id s).mul_const (q_star i - q₁ i)).const_add (q₁ i)
            exact h1.smul_const _
        have hf : (fun τ : ℝ => ∑ i : Fin 3, (σ τ i) • (Pi.single i (1 : ℝ) : Vec3)) = σ := by
          ext τ j; simp [Pi.single_apply]
        have hw : (∑ i : Fin 3, ((q_star - q₁) i) • (Pi.single i (1 : ℝ) : Vec3)) =
            q_star - q₁ := by
          ext j; simp [Pi.single_apply]
        rwa [hf, hw] at hsum
      have hγ_hd : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivAt γ (fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁)) s := by
        intro s hs
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hΦ_d : DifferentiableAt ℝ S.Φ_end_inv (σ s) :=
          ((((contDiffOn_pi.mpr S.Φ_end_inv_smooth).contDiffAt
            (S.Q_end_open.mem_nhds (hseg s hsT).1)).of_le (by simp)).differentiableAt one_ne_zero)
        exact hΦ_d.hasFDerivAt.comp_hasDerivAt s (hσ_hd s)
      -- Use unit dual functional `u` along `γ t - γ 0` to bound `euclidNorm3 (γ t - γ 0)` via 1D MVT:
      let Δy : Vec3 := γ t - γ 0
      by_cases hΔ0 : euclidNorm3 Δy = 0
      · rw [← hγ0]; linarith
      · have hΔ_pos : 0 < euclidNorm3 Δy :=
          lt_of_le_of_ne (euclidNorm3_nonneg Δy) (Ne.symm hΔ0)
        let φ1 : ℝ → ℝ := fun s =>
          (∑ i : Fin 3, Δy i * (γ s i - γ 0 i)) / euclidNorm3 Δy
        have hφ1_0 : φ1 0 = 0 := by dsimp [φ1]; simp
        have hφ1_t : φ1 t = euclidNorm3 Δy := by
          dsimp [φ1, Δy]
          have hsq : (∑ i : Fin 3, (γ t i - γ 0 i) * (γ t i - γ 0 i)) =
              (euclidNorm3 (γ t - γ 0)) ^ 2 := by
            rw [sq_euclidNorm3]; unfold euclidNormSq3
            refine Finset.sum_congr rfl fun i _ => by simp [pow_two]
          rw [hsq]
          field_simp [ne_of_gt hΔ_pos]
        have hφ1_hd : ∀ s ∈ Icc (0 : ℝ) t,
            HasDerivAt φ1
              ((∑ i : Fin 3, Δy i * fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁) i) /
                euclidNorm3 Δy) s := by
          intro s hs
          have hsum : HasDerivAt (fun τ => ∑ i : Fin 3, Δy i * (γ τ i - γ 0 i))
              (∑ i : Fin 3, Δy i * fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁) i) s := by
            refine HasDerivAt.fun_sum fun i _ => ?_
            let clm_i : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
            have hi : HasDerivAt (fun τ => γ τ i)
                (fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁) i) s :=
              clm_i.hasFDerivAt.comp_hasDerivAt s (hγ_hd s hs)
            exact (hi.sub_const (γ 0 i)).const_mul (Δy i)
          exact hsum.div_const (euclidNorm3 Δy)
        have hderiv_le : ∀ s ∈ Icc (0 : ℝ) t,
            (∑ i : Fin 3, Δy i * fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁) i) /
              euclidNorm3 Δy ≤ 1 / 2 := by
          intro s hs
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
          have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hsT.2 hT.2⟩
          let w' : Vec3 := fderiv ℝ S.Φ_end_inv (σ s) (q_star - q₁)
          have hcs : ∑ i : Fin 3, Δy i * w' i ≤ euclidNorm3 Δy * euclidNorm3 w' := by
            have hnn : 0 ≤ euclidNorm3 Δy * euclidNorm3 w' :=
              mul_nonneg (euclidNorm3_nonneg _) (euclidNorm3_nonneg _)
            by_cases hneg : ∑ i : Fin 3, Δy i * w' i ≤ 0
            · exact le_trans hneg hnn
            · push Not at hneg
              rw [← Real.sqrt_sq (le_of_lt hneg), ← Real.sqrt_sq hnn]
              refine Real.sqrt_le_sqrt ?_
              rw [mul_pow, sq_euclidNorm3, sq_euclidNorm3]
              unfold euclidNormSq3
              simp only [Fin.sum_univ_three]
              nlinarith [sq_nonneg (Δy 0 * w' 1 - Δy 1 * w' 0),
                         sq_nonneg (Δy 0 * w' 2 - Δy 2 * w' 0),
                         sq_nonneg (Δy 1 * w' 2 - Δy 2 * w' 1)]
          have hw'_le : euclidNorm3 w' ≤ L_star * euclidNorm3 (q_star - q₁) :=
            hΦinv_deriv_le (σ s) (hσ_in_cb s hs1) (hseg s hsT).1
              (le_trans hR₁ (hseg s hsT).2) (q_star - q₁)
          have hprod_le : L_star * euclidNorm3 (q_star - q₁) ≤ 1 / 2 := by
            have h1 : euclidNorm3 (q_star - q₁) ≤ 1 / (2 * L_star) :=
              le_trans (le_of_lt hq₁_dist) (min_le_right _ _)
            calc L_star * euclidNorm3 (q_star - q₁)
                ≤ L_star * (1 / (2 * L_star)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
              _ = 1 / 2 := by field_simp [ne_of_gt hL_pos]
          rw [div_le_iff₀ hΔ_pos]
          calc ∑ i : Fin 3, Δy i * w' i
              ≤ euclidNorm3 Δy * euclidNorm3 w' := hcs
            _ ≤ euclidNorm3 Δy * (1 / 2) :=
                mul_le_mul_of_nonneg_left (le_trans hw'_le hprod_le) (le_of_lt hΔ_pos)
            _ = (1 / 2) * euclidNorm3 Δy := by ring
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · dsimp [Δy] at hΔ0; exfalso; apply hΔ0; unfold euclidNorm3 euclidNormSq3; simp
        · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ1 _ ht_pos
            (fun s hs => (hφ1_hd s hs).continuousAt.continuousWithinAt)
            (fun s hs => hφ1_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
          rw [hφ1_t, hφ1_0, sub_zero, sub_zero] at hc_eq
          have hle := hderiv_le c ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
          rw [hc_eq, div_le_iff₀ ht_pos] at hle
          rw [← hγ0]
          have ht_le1 : t ≤ 1 := le_trans ht.2 hT.2
          linarith
    -- Let `T_sup = sSup J`; show `T_sup ∈ J` and `T_sup = 1`!
    have hJ_ne : J.Nonempty := ⟨0, h0_J⟩
    have hJ_bdd : BddAbove J := ⟨1, fun _ hT => hT.1.2⟩
    let T_sup : ℝ := sSup J
    have hT_sup_ge0 : 0 ≤ T_sup := le_csSup hJ_bdd h0_J
    have hT_sup_le1 : T_sup ≤ 1 := csSup_le hJ_ne fun _ hT => hT.1.2
    have hIio_in_J : ∀ t : ℝ, 0 ≤ t → t < T_sup →
        σ t ∈ S.Q_end ∧ euclidNorm3 (S.Φ_end_inv (σ t) - y_seq n₁) ≤ 1 / 2 := by
      intro t ht0 ht_lt
      obtain ⟨T, hTJ, htT⟩ := exists_lt_of_lt_csSup hJ_ne ht_lt
      exact hTJ.2 t ⟨ht0, le_of_lt htT⟩
    -- Prove `σ T_sup ∈ S.Q_end`:
    have hT_sup_Qend : σ T_sup ∈ S.Q_end ∧
        euclidNorm3 (S.Φ_end_inv (σ T_sup) - y_seq n₁) ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hT_sup_ge0 with hT0 | hT_pos
      · rw [← hT0]; exact h0_J.2 0 ⟨le_rfl, le_rfl⟩
      · -- Sequence `t_k = T_sup * (1 - 1 / (k + 2)) → T_sup` from `[0, T_sup)`:
        let t_k : ℕ → ℝ := fun k => T_sup * (1 - 1 / ((k : ℝ) + 2))
        have htk_range : ∀ k : ℕ, 0 ≤ t_k k ∧ t_k k < T_sup := fun k => by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
          have h2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          exact ⟨by dsimp [t_k]; nlinarith, by dsimp [t_k]; nlinarith⟩
        have htk_tend : Tendsto t_k atTop (nhds T_sup) := by
          have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
          have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          simpa [t_k] using (tendsto_const_nhds (x := T_sup)).mul h1
        let z_k : ℕ → Vec3 := fun k => S.Φ_end_inv (σ (t_k k))
        have hzk_in_cb : ∀ k : ℕ, z_k k ∈ euclidClosedBall3 (y_seq n₁) (1 / 2) := fun k => by
          have hb := (hIio_in_J (t_k k) (htk_range k).1 (htk_range k).2).2
          change euclidNormSq3 (z_k k - y_seq n₁) ≤ (1 / 2 : ℝ) ^ 2
          rw [← sq_euclidNorm3]
          nlinarith [euclidNorm3_nonneg (z_k k - y_seq n₁)]
        obtain ⟨z_lim, hz_lim_cb, φ_sub, hφ_mono, hzk_sub⟩ :=
          (isCompact_euclidClosedBall3 (y_seq n₁) (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto_subseq
            hzk_in_cb
        have hz_lim_dist : euclidNorm3 (z_lim - y_seq n₁) ≤ 1 / 2 := by
          have hsq : (euclidNorm3 (z_lim - y_seq n₁)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [sq_euclidNorm3]; exact hz_lim_cb
          nlinarith [euclidNorm3_nonneg (z_lim - y_seq n₁)]
        have hz_lim_norm : R₁ + 1 ≤ euclidNorm3 z_lim := by
          have hsplit : y_seq n₁ = (y_seq n₁ - z_lim) + z_lim := by abel
          have htri : euclidNorm3 (y_seq n₁) ≤
              euclidNorm3 (y_seq n₁ - z_lim) + euclidNorm3 z_lim := by
            conv_lhs => rw [hsplit]
            exact euclidNorm3_add_le _ _
          have hneg : y_seq n₁ - z_lim = -(z_lim - y_seq n₁) := by abel
          rw [hneg, euclidNorm3_neg3] at htri
          linarith
        have hz_lim_ext : z_lim ∈ exteriorBall3 S.R_end := by
          change S.R_end ^ 2 < euclidNormSq3 z_lim
          rw [← sq_euclidNorm3]
          nlinarith [S.R_end_pos]
        have hΦ_cont : ContinuousAt S.Φ_end z_lim :=
          ((contDiffOn_pi.mpr S.Φ_end_smooth).continuousOn.continuousAt
            ((isOpen_exteriorBall3 S.R_end).mem_nhds hz_lim_ext))
        have hΦ_sub_tend1 : Tendsto (fun k => S.Φ_end (z_k (φ_sub k))) atTop
            (nhds (S.Φ_end z_lim)) :=
          hΦ_cont.tendsto.comp hzk_sub
        have hΦ_eq_σ : ∀ k : ℕ, S.Φ_end (z_k (φ_sub k)) = σ (t_k (φ_sub k)) := fun k =>
          S.Φ_end_right_inv _ (hIio_in_J _ (htk_range (φ_sub k)).1 (htk_range (φ_sub k)).2).1
        have hσ_cont : Continuous σ :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hΦ_sub_tend2 : Tendsto (fun k => S.Φ_end (z_k (φ_sub k))) atTop
            (nhds (σ T_sup)) :=
          ((hσ_cont.tendsto T_sup).comp (htk_tend.comp hφ_mono.tendsto_atTop)).congr
            fun k => (hΦ_eq_σ k).symm
        have hΦ_zlim : S.Φ_end z_lim = σ T_sup :=
          tendsto_nhds_unique hΦ_sub_tend1 hΦ_sub_tend2
        have hσ_Tsup_Qend : σ T_sup ∈ S.Q_end := by
          rw [← hΦ_zlim]; exact S.Φ_end_maps hz_lim_ext
        have hinv_Tsup : S.Φ_end_inv (σ T_sup) = z_lim := by
          rw [← hΦ_zlim]; exact S.Φ_end_left_inv z_lim hz_lim_ext
        rw [hinv_Tsup]
        exact ⟨hσ_Tsup_Qend, hz_lim_dist⟩
    have hT_sup_in_J : T_sup ∈ J := by
      refine ⟨⟨hT_sup_ge0, hT_sup_le1⟩, fun t ht => ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hT_sup_Qend
      · exact hIio_in_J t ht.1 hlt
    -- Show `T_sup = 1` (otherwise openness of `S.Q_end` and `‖Φ_end_inv (σ t)‖ ≥ R₁` extend slightly past `T_sup`):
    have hT_sup_eq1 : T_sup = 1 := by
      by_contra hne1
      have hlt1 : T_sup < 1 := lt_of_le_of_ne hT_sup_le1 hne1
      have hσ_cont : Continuous σ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hΦinv_cont : ContinuousAt S.Φ_end_inv (σ T_sup) :=
        ((contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.continuousAt
          (S.Q_end_open.mem_nhds hT_sup_Qend.1))
      have hnorm_Tsup : R₁ + 1 < euclidNorm3 (S.Φ_end_inv (σ T_sup)) := by
        have hsplit : y_seq n₁ =
            (y_seq n₁ - S.Φ_end_inv (σ T_sup)) + S.Φ_end_inv (σ T_sup) := by abel
        have htri : euclidNorm3 (y_seq n₁) ≤
            euclidNorm3 (y_seq n₁ - S.Φ_end_inv (σ T_sup)) +
            euclidNorm3 (S.Φ_end_inv (σ T_sup)) := by
          have h := euclidNorm3_add_le
            (y_seq n₁ - S.Φ_end_inv (σ T_sup)) (S.Φ_end_inv (σ T_sup))
          rwa [← hsplit] at h
        have hneg : y_seq n₁ - S.Φ_end_inv (σ T_sup) =
            -(S.Φ_end_inv (σ T_sup) - y_seq n₁) := by abel
        rw [hneg, euclidNorm3_neg3] at htri
        linarith [hT_sup_Qend.2]
      have hev_ext : ∀ᶠ t in nhds T_sup,
          σ t ∈ S.Q_end ∧ R₁ < euclidNorm3 (S.Φ_end_inv (σ t)) := by
        have h1 : ∀ᶠ t in nhds T_sup, σ t ∈ S.Q_end :=
          (hσ_cont.continuousAt).preimage_mem_nhds (S.Q_end_open.mem_nhds hT_sup_Qend.1)
        have h2_c : ContinuousAt (fun t => euclidNorm3 (S.Φ_end_inv (σ t))) T_sup :=
          (continuous_euclidNorm3.continuousAt.comp hΦinv_cont).comp hσ_cont.continuousAt
        have h2 : ∀ᶠ t in nhds T_sup, R₁ < euclidNorm3 (S.Φ_end_inv (σ t)) :=
          h2_c.preimage_mem_nhds (Ioi_mem_nhds (lt_trans (by linarith) hnorm_Tsup))
        exact h1.and h2
      obtain ⟨δ_t, hδ_t_pos, hball_t⟩ := Metric.mem_nhds_iff.mp hev_ext
      let T' : ℝ := min 1 (T_sup + δ_t / 2)
      have hT'_gt : T_sup < T' := lt_min hlt1 (by linarith)
      have hT'_le1 : T' ≤ 1 := min_le_left _ _
      have hseg_T' : ∀ t ∈ Icc (0 : ℝ) T',
          σ t ∈ S.Q_end ∧ R₁ ≤ euclidNorm3 (S.Φ_end_inv (σ t)) := by
        intro t ht
        by_cases hle : t ≤ T_sup
        · obtain ⟨hq_e, hdist_e⟩ := hT_sup_in_J.2 t ⟨ht.1, hle⟩
          refine ⟨hq_e, ?_⟩
          have hsplit : y_seq n₁ =
              (y_seq n₁ - S.Φ_end_inv (σ t)) + S.Φ_end_inv (σ t) := by abel
          have htri : euclidNorm3 (y_seq n₁) ≤
              euclidNorm3 (y_seq n₁ - S.Φ_end_inv (σ t)) + euclidNorm3 (S.Φ_end_inv (σ t)) := by
            have h := euclidNorm3_add_le (y_seq n₁ - S.Φ_end_inv (σ t)) (S.Φ_end_inv (σ t))
            rwa [← hsplit] at h
          have hneg : y_seq n₁ - S.Φ_end_inv (σ t) = -(S.Φ_end_inv (σ t) - y_seq n₁) := by abel
          rw [hneg, euclidNorm3_neg3] at htri
          linarith
        · push Not at hle
          have hball_mem : t ∈ Metric.ball T_sup δ_t := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hle)]
            have hle_T' : T' ≤ T_sup + δ_t / 2 := min_le_right _ _
            linarith [ht.2]
          exact ⟨(hball_t hball_mem).1, le_of_lt (hball_t hball_mem).2⟩
      have hT'_in_J : T' ∈ J :=
        ⟨⟨le_trans hT_sup_ge0 (le_of_lt hT'_gt), hT'_le1⟩,
         fun t ht => ⟨(hseg_T' t ht).1, hmvt_bound T' ⟨le_trans hT_sup_ge0 (le_of_lt hT'_gt), hT'_le1⟩ hseg_T' t ht⟩⟩
      exact not_lt_of_ge (le_csSup hJ_bdd hT'_in_J) hT'_gt
    have h1_in_J : (1 : ℝ) ∈ J := hT_sup_eq1 ▸ hT_sup_in_J
    have hσ1 : σ 1 = q_star := by dsimp [σ]; simp
    obtain ⟨hq_e, hdist_e⟩ := h1_in_J.2 1 ⟨zero_le_one, le_rfl⟩
    rw [hσ1] at hq_e hdist_e
    refine ⟨hq_e, ?_⟩
    have hsplit : y_seq n₁ =
        (y_seq n₁ - S.Φ_end_inv q_star) + S.Φ_end_inv q_star := by abel
    have htri : euclidNorm3 (y_seq n₁) ≤
        euclidNorm3 (y_seq n₁ - S.Φ_end_inv q_star) + euclidNorm3 (S.Φ_end_inv q_star) := by
      have h := euclidNorm3_add_le (y_seq n₁ - S.Φ_end_inv q_star) (S.Φ_end_inv q_star)
      rwa [← hsplit] at h
    have hneg : y_seq n₁ - S.Φ_end_inv q_star = -(S.Φ_end_inv q_star - y_seq n₁) := by abel
    rw [hneg, euclidNorm3_neg3] at htri
    linarith
  · -- Frequently `euclidNorm3 (y_seq n) ≤ R₁ + 2`: extract convergent subsequence in `closedShell3 R₁ (R₁ + 2)`.
    rw [Filter.not_eventually] at hev_far
    have hfreq : ∃ᶠ n in atTop, y_seq n ∈ closedShell3 R₁ (R₁ + 2) := by
      refine hev_far.mono fun n hn => ?_
      push Not at hn
      exact ⟨by rw [← sq_euclidNorm3]; nlinarith [hy_ge n],
             by rw [← sq_euclidNorm3]; nlinarith [euclidNorm3_nonneg (y_seq n)]⟩
    obtain ⟨φ_sub, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨y_lim, hy_lim_mem, ψ_sub, hψ_mono, hy_sub⟩ :=
      (isCompact_closedShell3 R₁ (R₁ + 2)).tendsto_subseq hφ_mem
    have hy_lim_ge : R₁ ≤ euclidNorm3 y_lim := by
      rw [← Real.sqrt_sq (le_of_lt hR₁_pos)]
      exact Real.sqrt_le_sqrt hy_lim_mem.1
    have hy_lim_ext : y_lim ∈ exteriorBall3 S.R_end := by
      change S.R_end ^ 2 < euclidNormSq3 y_lim
      rw [← sq_euclidNorm3]; nlinarith [S.R_end_pos]
    have hΦ_cont : ContinuousAt S.Φ_end y_lim :=
      ((contDiffOn_pi.mpr S.Φ_end_smooth).continuousOn.continuousAt
        ((isOpen_exteriorBall3 S.R_end).mem_nhds hy_lim_ext))
    have ht1 : Tendsto (fun k => S.Φ_end (y_seq (φ_sub (ψ_sub k)))) atTop
        (nhds (S.Φ_end y_lim)) :=
      hΦ_cont.tendsto.comp hy_sub
    have ht2 : Tendsto (fun k => S.Φ_end (y_seq (φ_sub (ψ_sub k)))) atTop (nhds q_star) :=
      htend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hΦ_eq : S.Φ_end y_lim = q_star := tendsto_nhds_unique ht1 ht2
    rw [← hΦ_eq, S.Φ_end_left_inv y_lim hy_lim_ext]
    exact ⟨S.Φ_end_maps hy_lim_ext, hy_lim_ge⟩

/-- For every target end radius `R₁ > S.R_end`, there exists `R₂ > R₁` such that every `A.Φ`-orbit
starting in `exteriorBall3 R₂` remains inside `S.Q_end` with end-chart radius strictly exceeding
`R₁` for all `θ ∈ ℝ`. -/
lemma exists_end_orbit_trapping_radius4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {R₁ : ℝ} (hR₁ : S.R_end < R₁) :
    ∃ R₂ : ℝ, R₁ < R₂ ∧
      ∀ θ : ℝ, ∀ y ∈ exteriorBall3 R₂,
        exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end ∧
        S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)) ∈ exteriorBall3 R₁ := by
  let S₀ := S.toExterior
  let R_b : ℝ := max (R₁ + 1) (asymptoticSchurRadius S)
  have hRb_ge_spd : asymptoticSchurRadius S ≤ R_b := le_max_right _ _
  have hRb_gt_R₁ : R₁ < R_b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRb_gt_end : S.R_end < R_b := lt_trans hR₁ hRb_gt_R₁
  have hRb_pos : 0 < R_b := lt_trans S.R_end_pos hRb_gt_end
  -- Barrier sphere `S_bar = S.Φ_end '' euclidSphere3 0 R_b ⊆ S.Q_end ⊆ S₀.Q`:
  let Sph_b : Set Vec3 := euclidSphere3 0 R_b
  have hSph_b_sub_end : Sph_b ⊆ exteriorBall3 S.R_end := by
    intro y hy
    change S.R_end ^ 2 < euclidNormSq3 y
    have hsq : euclidNormSq3 y = R_b ^ 2 := by simpa [Sph_b, euclidSphere3] using hy
    rw [hsq]; nlinarith [S.R_end_pos]
  let S_bar : Set Vec3 := S.Φ_end '' Sph_b
  have hS_bar_compact : IsCompact S_bar :=
    (isCompact_euclidSphere3 0 (le_of_lt hRb_pos)).image_of_continuousOn
      ((contDiffOn_pi.mpr S.Φ_end_smooth).continuousOn.mono hSph_b_sub_end)
  have hS_bar_sub_Q : S_bar ⊆ S₀.Q := by
    rintro _ ⟨y, hy, rfl⟩
    exact S.Q_end_sub_Q (S.Φ_end_maps (hSph_b_sub_end hy))
  -- Compact `[0, 2π]`-sweep of `S_bar`:
  let K_sweep : Set Vec3 :=
    (fun p : ℝ × Vec3 => exteriorSpatialFlow3 S A p.1 p.2) ''
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ S_bar)
  have hK_sweep_compact : IsCompact K_sweep :=
    (isCompact_Icc.prod hS_bar_compact).image_of_continuousOn
      ((contDiffOn_exteriorSpatialFlow3 S A).continuousOn.mono
        (Set.prod_mono (Set.subset_univ _) hS_bar_sub_Q))
  have hK_sweep_sub_Q : K_sweep ⊆ S₀.Q := by
    rintro _ ⟨⟨θ, q⟩, ⟨_, hq⟩, rfl⟩
    exact exteriorSpatialFlow3_maps S A θ (hS_bar_sub_Q hq)
  -- `K_out := {q ∈ K_sweep | q ∈ S.Q_end ∧ R_b ≤ euclidNorm3 (S.Φ_end_inv q)}` is closed, hence compact!
  let K_out : Set Vec3 := {q ∈ K_sweep | q ∈ S.Q_end ∧ R_b ≤ euclidNorm3 (S.Φ_end_inv q)}
  have hK_out_closed : IsClosed K_out := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq q_lim hseq_mem hseq_tend
    have hq_K : q_lim ∈ K_sweep := hK_sweep_compact.isClosed.mem_of_tendsto hseq_tend
      (Eventually.of_forall fun n => (hseq_mem n).1)
    let y_seq : ℕ → Vec3 := fun n => S.Φ_end_inv (seq n)
    have hΦ_y : ∀ n : ℕ, S.Φ_end (y_seq n) = seq n :=
      fun n => S.Φ_end_right_inv _ (hseq_mem n).2.1
    have hout := mem_endOuterClosed_of_tendsto4 S hRb_ge_spd
      (fun n => (hseq_mem n).2.2) (hK_sweep_sub_Q hq_K)
      (hseq_tend.congr fun n => (hΦ_y n).symm)
    exact ⟨hq_K, hout.1, hout.2⟩
  have hK_out_compact : IsCompact K_out :=
    hK_sweep_compact.of_isClosed_subset hK_out_closed fun _ hq => hq.1
  have hy₀_sph : (![R_b, 0, 0] : Vec3) ∈ Sph_b := by
    change euclidNormSq3 (![R_b, 0, 0] - 0) = R_b ^ 2
    unfold euclidNormSq3; simp [Fin.sum_univ_three]
  have hq₀_Kout : S.Φ_end ![R_b, 0, 0] ∈ K_out := by
    refine ⟨⟨(0, S.Φ_end ![R_b, 0, 0]),
      ⟨⟨le_rfl, by positivity⟩, ⟨![R_b, 0, 0], hy₀_sph, rfl⟩⟩,
      exteriorSpatialFlow3_zero S A (S.Q_end_sub_Q (S.Φ_end_maps (hSph_b_sub_end hy₀_sph)))⟩,
      S.Φ_end_maps (hSph_b_sub_end hy₀_sph), ?_⟩
    rw [S.Φ_end_left_inv _ (hSph_b_sub_end hy₀_sph)]
    unfold euclidNorm3 euclidNormSq3
    simp [Fin.sum_univ_three, Real.sqrt_sq (le_of_lt hRb_pos)]
  have hΦinv_cont : ContinuousOn (fun q => euclidNorm3 (S.Φ_end_inv q)) K_out :=
    (continuous_euclidNorm3.comp_continuousOn
      (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn).mono fun _ hq => hq.2.1
  obtain ⟨q_max, hq_max_mem, hq_max_ge⟩ :=
    hK_out_compact.exists_isMaxOn ⟨S.Φ_end ![R_b, 0, 0], hq₀_Kout⟩ hΦinv_cont
  let R₂ : ℝ := max (R_b + 1) (euclidNorm3 (S.Φ_end_inv q_max) + 1)
  have hR₂_gt_Rb : R_b < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R₂, lt_trans hRb_gt_R₁ hR₂_gt_Rb, ?_⟩
  -- First prove for `θ ∈ Icc 0 (2π)`, then reduce arbitrary `θ ∈ ℝ` modulo `2π`!
  have hIcc_stay : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ exteriorBall3 R₂,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end ∧
      R_b < euclidNorm3 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y))) := by
    intro θ hθ y hy
    have hR₂_pos : 0 < R₂ := lt_trans hRb_pos hR₂_gt_Rb
    have hy_norm : R₂ < euclidNorm3 y := euclidNorm3_gt_of_mem_exteriorBall3 hR₂_pos hy
    have hy_end : y ∈ exteriorBall3 S.R_end := by
      change S.R_end ^ 2 < euclidNormSq3 y
      rw [← sq_euclidNorm3]; nlinarith [S.R_end_pos]
    let q_t : ℝ → Vec3 := fun τ => exteriorSpatialFlow3 S A τ (S.Φ_end y)
    have hqt_cont : Continuous q_t := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => exteriorSpatialFlow3 S A p.1 p.2)
          (Set.univ ×ˢ S₀.Q) := contDiffOn_exteriorSpatialFlow3 S A
      have hq_y : S.Φ_end y ∈ S₀.Q := S.Q_end_sub_Q (S.Φ_end_maps hy_end)
      exact h1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun τ => ⟨trivial, hq_y⟩
    let U_b : Set Vec3 := {q ∈ S.Q_end | R_b < euclidNorm3 (S.Φ_end_inv q)}
    have hUb_open : IsOpen U_b := by
      have hinv_c : ContinuousOn (fun q => euclidNorm3 (S.Φ_end_inv q)) S.Q_end :=
        continuous_euclidNorm3.comp_continuousOn
          (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn
      exact hinv_c.isOpen_inter_preimage S.Q_end_open isOpen_Ioi
    by_contra hbad
    let Bad : Set ℝ := {τ ∈ Icc (0 : ℝ) θ | q_t τ ∉ U_b}
    have hθ_Bad : θ ∈ Bad := ⟨⟨hθ.1, le_rfl⟩, hbad⟩
    let θ_inf : ℝ := sInf Bad
    have hBad_ne : Bad.Nonempty := ⟨θ, hθ_Bad⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ hτ => hτ.1.1⟩
    have hBad_closed : IsClosed Bad :=
      isClosed_Icc.inter (hUb_open.isClosed_compl.preimage hqt_cont)
    have hθ_inf_Bad : θ_inf ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have h0_Ub : q_t 0 ∈ U_b := by
      dsimp [q_t, U_b]
      rw [exteriorSpatialFlow3_zero S A (S.Q_end_sub_Q (S.Φ_end_maps hy_end)),
          S.Φ_end_left_inv y hy_end]
      exact ⟨S.Φ_end_maps hy_end, lt_trans hR₂_gt_Rb hy_norm⟩
    have hθ_inf_pos : 0 < θ_inf :=
      lt_of_le_of_ne hθ_inf_Bad.1.1 fun h0 => hθ_inf_Bad.2 (h0 ▸ h0_Ub)
    -- Approach `θ_inf` from `[0, θ_inf)` where `q_t τ ∈ U_b`:
    let τ_k : ℕ → ℝ := fun k => θ_inf * (1 - 1 / ((k : ℝ) + 2))
    have hτk_lt : ∀ k : ℕ, 0 ≤ τ_k k ∧ τ_k k < θ_inf := fun k => by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have h2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by dsimp [τ_k]; nlinarith, by dsimp [τ_k]; nlinarith⟩
    have hτk_Ub : ∀ k : ℕ, q_t (τ_k k) ∈ U_b := by
      intro k
      by_contra hnot
      have h_in_Bad : τ_k k ∈ Bad :=
        ⟨⟨(hτk_lt k).1, le_trans (le_of_lt (hτk_lt k).2) hθ_inf_Bad.1.2⟩, hnot⟩
      exact not_lt_of_ge (csInf_le hBad_bdd h_in_Bad) (hτk_lt k).2
    have hτk_tend : Tendsto τ_k atTop (nhds θ_inf) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa [τ_k] using (tendsto_const_nhds (x := θ_inf)).mul h1
    have hq_inf_Q : q_t θ_inf ∈ S₀.Q :=
      exteriorSpatialFlow3_maps S A θ_inf (S.Q_end_sub_Q (S.Φ_end_maps hy_end))
    have hq_inf_out := mem_endOuterClosed_of_tendsto4 S hRb_ge_spd
      (y_seq := fun k => S.Φ_end_inv (q_t (τ_k k)))
      (fun k => le_of_lt (hτk_Ub k).2) hq_inf_Q
      ((hqt_cont.tendsto θ_inf).comp hτk_tend |>.congr fun k =>
        (S.Φ_end_right_inv _ (hτk_Ub k).1).symm)
    have hnorm_eq : euclidNorm3 (S.Φ_end_inv (q_t θ_inf)) = R_b :=
      le_antisymm
        (not_lt.mp fun hgt => hθ_inf_Bad.2 ⟨hq_inf_out.1, hgt⟩)
        hq_inf_out.2
    have hq_inf_S : q_t θ_inf ∈ S_bar := by
      refine ⟨S.Φ_end_inv (q_t θ_inf), ?_, S.Φ_end_right_inv _ hq_inf_out.1⟩
      change euclidNormSq3 (S.Φ_end_inv (q_t θ_inf) - 0) = R_b ^ 2
      rw [sub_zero, ← sq_euclidNorm3, hnorm_eq]
    have hθ_inf_le_2pi : θ_inf ≤ 2 * Real.pi := le_trans hθ_inf_Bad.1.2 hθ.2
    have hy_in_Kout : S.Φ_end y ∈ K_out := by
      have hback : S.Φ_end y = exteriorSpatialFlow3 S A (2 * Real.pi - θ_inf) (q_t θ_inf) := by
        dsimp [q_t]
        rw [← exteriorSpatialFlow3_add S A (2 * Real.pi - θ_inf) θ_inf
          (S.Q_end_sub_Q (S.Φ_end_maps hy_end)), sub_add_cancel,
          exteriorSpatialFlow3_period S A (S.Q_end_sub_Q (S.Φ_end_maps hy_end))]
      refine ⟨⟨(2 * Real.pi - θ_inf, q_t θ_inf),
        ⟨⟨by linarith, by linarith⟩, hq_inf_S⟩, hback.symm⟩,
        S.Φ_end_maps hy_end, ?_⟩
      rw [S.Φ_end_left_inv y hy_end]
      exact le_of_lt (lt_trans hR₂_gt_Rb hy_norm)
    have hle_max : euclidNorm3 y ≤ euclidNorm3 (S.Φ_end_inv q_max) := by
      have h : euclidNorm3 (S.Φ_end_inv (S.Φ_end y)) ≤ euclidNorm3 (S.Φ_end_inv q_max) :=
        hq_max_ge hy_in_Kout
      rwa [S.Φ_end_left_inv y hy_end] at h
    have : R₂ ≤ euclidNorm3 (S.Φ_end_inv q_max) + 1 := by linarith
    have : euclidNorm3 (S.Φ_end_inv q_max) + 1 ≤ R₂ := le_max_right _ _
    linarith
  intro θ y hy
  -- Reduce `θ` modulo `2 * Real.pi` into `[0, 2 * Real.pi]`:
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := Int.floor (θ / (2 * Real.pi))
  let θ_mod : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ_mod_mem : θ_mod ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ h2pi_pos).mp hle
      dsimp [θ_mod]; linarith
    · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ h2pi_pos).mp hlt
      dsimp [θ_mod]; linarith
  have hq_y : S.Φ_end y ∈ S₀.Q := by
    have hR₂_pos : 0 < R₂ := lt_trans hRb_pos hR₂_gt_Rb
    have hy_norm : R₂ < euclidNorm3 y := euclidNorm3_gt_of_mem_exteriorBall3 hR₂_pos hy
    have hy_end : y ∈ exteriorBall3 S.R_end := by
      change S.R_end ^ 2 < euclidNormSq3 y
      rw [← sq_euclidNorm3]; nlinarith [S.R_end_pos]
    exact S.Q_end_sub_Q (S.Φ_end_maps hy_end)
  have hper_int : ∀ m : ℤ, ∀ α : ℝ,
      exteriorSpatialFlow3 S A (α + (m : ℝ) * (2 * Real.pi)) (S.Φ_end y) =
        exteriorSpatialFlow3 S A α (S.Φ_end y) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro α; simp
    | succ n ih =>
      intro α
      push_cast at ih ⊢
      have heq : α + ((n : ℝ) + 1) * (2 * Real.pi) =
          (α + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [heq, exteriorSpatialFlow3_add S A _ (2 * Real.pi) hq_y,
          exteriorSpatialFlow3_period S A hq_y, ih α]
    | pred n ih =>
      intro α
      push_cast at ih ⊢
      have h1 := ih (α - 2 * Real.pi)
      have heq1 : (α - 2 * Real.pi) + -(n : ℝ) * (2 * Real.pi) =
          α + (-(n : ℝ) - 1) * (2 * Real.pi) := by ring
      rw [heq1] at h1
      have h2 := exteriorSpatialFlow3_add S A (α - 2 * Real.pi) (2 * Real.pi) hq_y
      rw [sub_add_cancel, exteriorSpatialFlow3_period S A hq_y] at h2
      exact h1.trans h2.symm
  have hθ_eq : exteriorSpatialFlow3 S A θ (S.Φ_end y) =
      exteriorSpatialFlow3 S A θ_mod (S.Φ_end y) := by
    have : θ = θ_mod + (k : ℝ) * (2 * Real.pi) := by dsimp [θ_mod]; ring
    conv_lhs => rw [this]
    exact hper_int k θ_mod
  rw [hθ_eq]
  obtain ⟨h1, h2⟩ := hIcc_stay θ_mod hθ_mod_mem y hy
  refine ⟨h1, ?_⟩
  change R₁ ^ 2 < euclidNormSq3 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ_mod (S.Φ_end y)))
  rw [← sq_euclidNorm3]
  have hR₁_nn : 0 ≤ R₁ := le_of_lt (lt_trans S.R_end_pos hR₁)
  have hlt : R₁ < euclidNorm3 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ_mod (S.Φ_end y))) :=
    lt_trans hRb_gt_R₁ h2
  nlinarith

/-! ### 2. End Killing identity, second-derivative decay, radial Gronwall & `𝔰𝔬(3)` limit `Ω_∞` -/

lemma jacobianMat4_stationaryEndInv4_mul_map
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    jacobianMat4 (stationaryEndInv4 S) (stationaryEndMap4 S.τ_end S.Φ_end x_end) *
      jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end = 1 := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hV : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4 S.Q_end_open
  have hΨ_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end :=
    (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨinv_d : DifferentiableAt ℝ (stationaryEndInv4 S)
      (stationaryEndMap4 S.τ_end S.Φ_end x_end) :=
    (((contDiffOn_stationaryEndInv4 S).contDiffAt
      (hV.mem_nhds (mapsTo_stationaryEndMap4 S hx))).of_le
      (by simp)).differentiableAt one_ne_zero
  have hev : (stationaryEndInv4 S ∘ stationaryEndMap4 S.τ_end S.Φ_end) =ᶠ[nhds x_end] id := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact stationaryEndInv4_left_inv S hz
  rw [← jacobianMat4_comp hΨinv_d hΨ_d]
  ext a b
  rw [Matrix.one_apply]
  change pderiv4 b (fun z => (stationaryEndInv4 S ∘ stationaryEndMap4 S.τ_end S.Φ_end) z a) x_end =
    if a = b then 1 else 0
  rw [pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz a) b]
  change (fderiv ℝ (coordCLM4 a : Vec4 → ℝ) x_end) (basisVec4 b) = if a = b then 1 else 0
  rw [(coordCLM4 a).fderiv, coordCLM4_apply, basisVec4_apply, eq_comm]

lemma jacobianMat4_stationaryEndMap4_mul_inv
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end *
      jacobianMat4 (stationaryEndInv4 S) (stationaryEndMap4 S.τ_end S.Φ_end x_end) = 1 := by
  let x := stationaryEndMap4 S.τ_end S.Φ_end x_end
  have hxQ : x ∈ stationaryCylinder4 S.Q_end := mapsTo_stationaryEndMap4 S hx
  have hinv_x : stationaryEndInv4 S x = x_end := stationaryEndInv4_left_inv S hx
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hV : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4 S.Q_end_open
  have hΨinv_d : DifferentiableAt ℝ (stationaryEndInv4 S) x :=
    (((contDiffOn_stationaryEndInv4 S).contDiffAt (hV.mem_nhds hxQ)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) (stationaryEndInv4 S x) := by
    rw [hinv_x]
    exact (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hev : (stationaryEndMap4 S.τ_end S.Φ_end ∘ stationaryEndInv4 S) =ᶠ[nhds x] id := by
    filter_upwards [hV.mem_nhds hxQ] with z hz
    exact stationaryEndMap4_right_inv S hz
  have hcomp := jacobianMat4_comp hΨ_d hΨinv_d
  rw [hinv_x] at hcomp
  rw [← hcomp]
  ext a b
  rw [Matrix.one_apply]
  change pderiv4 b (fun z => (stationaryEndMap4 S.τ_end S.Φ_end ∘ stationaryEndInv4 S) z a) x =
    if a = b then 1 else 0
  rw [pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz a) b]
  change (fderiv ℝ (coordCLM4 a : Vec4 → ℝ) x) (basisVec4 b) = if a = b then 1 else 0
  rw [(coordCLM4 a).fderiv, coordCLM4_apply, basisVec4_apply, eq_comm]

lemma isUnit_det_jacobianMat4_stationaryEndMap4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    IsUnit (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end,
          jacobianMat4 (stationaryEndInv4 S) (stationaryEndMap4 S.τ_end S.Φ_end x_end),
          jacobianMat4_stationaryEndMap4_mul_inv S hx,
          jacobianMat4_stationaryEndInv4_mul_map S hx⟩, rfl⟩

lemma endKillingVec4_eq_inv_jacobian_mulVec
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    endKillingVec4 S A x_end =
      (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end)⁻¹.mulVec
        (A.Z (stationaryEndMap4 S.τ_end S.Φ_end x_end)) := by
  let x := stationaryEndMap4 S.τ_end S.Φ_end x_end
  have hV : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4 S.Q_end_open
  have hΨinv_d : DifferentiableAt ℝ (stationaryEndInv4 S) x :=
    (((contDiffOn_stationaryEndInv4 S).contDiffAt
      (hV.mem_nhds (mapsTo_stationaryEndMap4 S hx))).of_le
      (by simp)).differentiableAt one_ne_zero
  have hinv_mat :
      (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end)⁻¹ =
        jacobianMat4 (stationaryEndInv4 S) x :=
    Matrix.inv_eq_left_inv (jacobianMat4_stationaryEndInv4_mul_map S hx)
  rw [hinv_mat]
  unfold endKillingVec4
  change fderiv ℝ (stationaryEndInv4 S) x (A.Z x) =
    (jacobianMat4 (stationaryEndInv4 S) x).mulVec (A.Z x)
  have hlin : fderiv ℝ (stationaryEndInv4 S) x (A.Z x) =
      ∑ b : Fin 4, (A.Z x b) • fderiv ℝ (stationaryEndInv4 S) x (basisVec4 b) := by
    conv_lhs => rw [vec4_eq_sum_basisVec4 (A.Z x)]
    simp [map_sum, map_smul]
  rw [hlin]
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jacobianMat4_eq_fderiv_apply hΨinv_d a b, mul_comm]

/-- `endKillingVec4 S A` is a smooth Killing vector field of `endMetric4 S` on
`stationaryCylinder4 (exteriorBall3 S.R_end)`. -/
lemma isKillingField4_endKillingVec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    IsKillingField4 (endKillingVec4 S A) (endMetric4 S)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hV : IsOpen (stationaryCylinder4 S.toExterior.Ω₃) :=
    isOpen_stationaryCylinder4 S.toExterior.isOpen_Ω₃
  have hE : IsOpen S.toExterior.exteriorDomain :=
    isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
  have hE_sub : S.toExterior.exteriorDomain ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
    fun _ hx => S.toExterior.Q_sub_Ω₃ hx
  have hmaps : MapsTo (stationaryEndMap4 S.τ_end S.Φ_end) U S.toExterior.exteriorDomain :=
    fun _ hx => S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx)
  have hg_lor : IsSmoothLorentzianMetric4 S.toExterior.g (stationaryCylinder4 S.toExterior.Ω₃) :=
    ⟨hV, S.toExterior.vacuum.smooth, S.toExterior.vacuum.lorentzian⟩
  have hpb := isKillingField4_pullback_immersion4
    hU hV hU hE (Subset.refl U) hE_sub hmaps
    (contDiffOn_stationaryEndMap4 S)
    (fun _ hz => isUnit_det_jacobianMat4_stationaryEndMap4 S hz)
    hg_lor A.periodic_flow.killing
  refine ⟨fun μ => (hpb.smooth μ).congr fun z hz =>
            congr_fun (endKillingVec4_eq_inv_jacobian_mulVec S A hz) μ,
          fun z hz a b => ?_⟩
  have hev : endKillingVec4 S A =ᶠ[nhds z]
      fun w => (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) w)⁻¹.mulVec
        (A.Z (stationaryEndMap4 S.τ_end S.Φ_end w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact endKillingVec4_eq_inv_jacobian_mulVec S A hw
  have hlie_eq :
      lieDerivMetric4 (endKillingVec4 S A) (endMetric4 S) z a b =
        lieDerivMetric4
          (fun w => (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) w)⁻¹.mulVec
            (A.Z (stationaryEndMap4 S.τ_end S.Φ_end w)))
          (endMetric4 S) z a b := by
    unfold lieDerivMetric4
    rw [hev.self_of_nhds]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw ρ) a]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw ρ) b]
  rw [hlie_eq]
  exact hpb.killing z hz a b

lemma exteriorKilling_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) :
    A.Z (stationaryFlow4 s x) = A.Z x := by
  have hsx : stationaryFlow4 s x ∈ S.toExterior.exteriorDomain := by
    change spatialProj4 (stationaryFlow4 s x) ∈ S.toExterior.Q
    rwa [spatialProj4_stationaryFlow4_eq]
  ext μ
  rw [← A.periodic_flow.flow_generator (stationaryFlow4 s x) hsx μ,
      ← A.periodic_flow.flow_generator x hx μ]
  have hfn : (fun θ : ℝ => A.Φ θ (stationaryFlow4 s x) μ) =
      fun θ : ℝ => stationaryFlow4 s (A.Φ θ x) μ := by
    ext θ
    rw [A.periodic_flow.flow_stationary θ s x hx]
  rw [hfn]
  refine Fin.cases ?_ ?_ μ
  · have h0 : (fun θ : ℝ => stationaryFlow4 s (A.Φ θ x) 0) =
        fun θ : ℝ => A.Φ θ x 0 + s := by
      ext θ; simp [stationaryFlow4, spacetimePoint4]
    rw [h0, deriv_add_const]
  · intro i
    have hi : (fun θ : ℝ => stationaryFlow4 s (A.Φ θ x) i.succ) =
        fun θ : ℝ => A.Φ θ x i.succ := by
      ext θ; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [hi]

lemma exteriorMetric_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (s : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.toExterior.Ω₃) :
    S.toExterior.g (stationaryFlow4 s x) = S.toExterior.g x := by
  have h0_flow : stationaryFlow4 0 x = x := by
    ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  ext a b
  have hhd : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => S.toExterior.g (stationaryFlow4 τ x) a b) 0 t := by
    intro t
    have htx : stationaryFlow4 t x ∈ stationaryCylinder4 S.toExterior.Ω₃ := by
      change spatialProj4 (stationaryFlow4 t x) ∈ S.toExterior.Ω₃
      rwa [spatialProj4_stationaryFlow4_eq]
    have hk := S.toExterior.stationary_killing.killing (stationaryFlow4 t x) htx a b
    unfold lieDerivMetric4 stationaryVec4 at hk
    have hp0 : pderiv4 0 (fun z => S.toExterior.g z a b) (stationaryFlow4 t x) = 0 := by
      simpa [basisVec4_apply, pderiv4_const] using hk
    have hg_d : DifferentiableAt ℝ (fun z => S.toExterior.g z a b) (stationaryFlow4 t x) :=
      (((S.toExterior.vacuum.smooth a b).contDiffAt
        ((isOpen_stationaryCylinder4 S.toExterior.isOpen_Ω₃).mem_nhds htx)).of_le
          (by simp)).differentiableAt one_ne_zero
    have hray : HasDerivAt (fun τ : ℝ => stationaryFlow4 τ x) (basisVec4 0) t := by
      have hcoord : ∀ μ : Fin 4,
          HasDerivAt (fun τ : ℝ => stationaryFlow4 τ x μ) (basisVec4 0 μ) t := by
        intro μ
        refine Fin.cases ?_ ?_ μ
        · have hfn : (fun τ : ℝ => stationaryFlow4 τ x 0) = fun τ : ℝ => x 0 + τ := by
            ext τ; simp [stationaryFlow4, spacetimePoint4]
          rw [hfn]
          simpa [basisVec4_apply] using (hasDerivAt_id t).const_add (x 0)
        · intro i
          have hfn : (fun τ : ℝ => stationaryFlow4 τ x i.succ) = fun _ : ℝ => x i.succ := by
            ext τ; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          rw [hfn]
          simpa [basisVec4_apply] using hasDerivAt_const t (x i.succ)
      have hsum : HasDerivAt (fun τ : ℝ => ∑ μ : Fin 4, (stationaryFlow4 τ x μ) • basisVec4 μ)
          (∑ μ : Fin 4, (basisVec4 0 μ) • basisVec4 μ) t :=
        HasDerivAt.fun_sum fun μ _ => (hcoord μ).smul_const (basisVec4 μ)
      have hf : (fun τ : ℝ => ∑ μ : Fin 4, (stationaryFlow4 τ x μ) • basisVec4 μ) =
          fun τ => stationaryFlow4 τ x := by
        ext τ ν; simp [Finset.sum_apply, basisVec4_apply]
      have hw : (∑ μ : Fin 4, (basisVec4 0 μ) • basisVec4 μ) = basisVec4 0 :=
        (vec4_eq_sum_basisVec4 (basisVec4 0)).symm
      rwa [hf, hw] at hsum
    have hcomp := hg_d.hasFDerivAt.comp_hasDerivAt t hray
    have hval : fderiv ℝ (fun z => S.toExterior.g z a b) (stationaryFlow4 t x) (basisVec4 0) = 0 :=
      hp0
    rwa [hval] at hcomp
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
      (fun τ : ℝ => S.toExterior.g (stationaryFlow4 τ x) a b) (fun _ => (0 : ℝ)) hs_neg
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => hhd t)
    rw [h0_flow] at hc
    have hdiv : (S.toExterior.g x a b - S.toExterior.g (stationaryFlow4 s x) a b) / (0 - s) = 0 :=
      hc.symm
    have hne : (0 : ℝ) - s ≠ 0 := by linarith
    have hsub := (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith
  · rw [h0_flow]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
      (fun τ : ℝ => S.toExterior.g (stationaryFlow4 τ x) a b) (fun _ => (0 : ℝ)) hs_pos
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => hhd t)
    rw [h0_flow] at hc
    have hdiv : (S.toExterior.g (stationaryFlow4 s x) a b - S.toExterior.g x a b) / (s - 0) = 0 :=
      hc.symm
    have hne : s - 0 ≠ 0 := by linarith
    have hsub := (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith

lemma jacobianMat4_stationaryFlow4 (s : ℝ) (z : Vec4) :
    jacobianMat4 (stationaryFlow4 s) z = 1 := by
  ext a b
  rw [Matrix.one_apply]
  change pderiv4 b (fun w => stationaryFlow4 s w a) z = if a = b then 1 else 0
  refine Fin.cases ?_ ?_ a
  · have hfn : (fun w : Vec4 => stationaryFlow4 s w 0) = fun w => w 0 + s := by
      ext w; simp [stationaryFlow4, spacetimePoint4]
    rw [hfn]
    have hd : HasFDerivAt (fun w : Vec4 => w 0 + s) (coordCLM4 0) z := by
      simpa using (coordCLM4 0).hasFDerivAt.add_const s
    change (fderiv ℝ (fun w : Vec4 => w 0 + s) z) (basisVec4 b) = if 0 = b then 1 else 0
    rw [hd.fderiv, coordCLM4_apply, basisVec4_apply, eq_comm]
  · intro i
    have hfn : (fun w : Vec4 => stationaryFlow4 s w i.succ) = fun w => w i.succ := by
      ext w; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [hfn]
    change (fderiv ℝ (coordCLM4 i.succ : Vec4 → ℝ) z) (basisVec4 b) = if i.succ = b then 1 else 0
    rw [(coordCLM4 i.succ).fderiv, coordCLM4_apply, basisVec4_apply, eq_comm]

lemma contDiff_stationaryFlow4_top (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 s) := by
  refine contDiff_pi.mpr fun μ => Fin.cases ?_ ?_ μ
  · have h0 : (fun x : Vec4 => stationaryFlow4 s x 0) = fun x => x 0 + s := by
      ext x; simp [stationaryFlow4, spacetimePoint4]
    rw [h0]; exact (coordCLM4 0).contDiff.add contDiff_const
  · intro i
    have hi : (fun x : Vec4 => stationaryFlow4 s x i.succ) = fun x => x i.succ := by
      ext x; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [hi]; exact (coordCLM4 i.succ).contDiff

lemma endMetric4_stationaryFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (s : ℝ) {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    endMetric4 S (stationaryFlow4 s x_end) = endMetric4 S x_end := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hsx : stationaryFlow4 s x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (stationaryFlow4 s x_end) ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_stationaryFlow4_eq]
  have hst_d : ∀ w : Vec4, DifferentiableAt ℝ (stationaryFlow4 s) w := fun w =>
    ((contDiff_stationaryFlow4_top s).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hΨ_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end :=
    (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_s_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) (stationaryFlow4 s x_end) :=
    (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hsx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hJ_eq : jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) (stationaryFlow4 s x_end) =
      jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end := by
    have h1 := jacobianMat4_comp hΨ_s_d (hst_d x_end)
    rw [jacobianMat4_stationaryFlow4, Matrix.mul_one] at h1
    have h2 := jacobianMat4_comp (hst_d (stationaryEndMap4 S.τ_end S.Φ_end x_end)) hΨ_d
    rw [jacobianMat4_stationaryFlow4, Matrix.one_mul] at h2
    have hcomm : stationaryEndMap4 S.τ_end S.Φ_end ∘ stationaryFlow4 s =
        stationaryFlow4 s ∘ stationaryEndMap4 S.τ_end S.Φ_end := by
      ext w μ; exact congr_fun (stationaryEndMap4_stationaryFlow4 S s w) μ
    rw [← h1, hcomm, h2]
  have hx_Ω : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈ stationaryCylinder4 S.toExterior.Ω₃ :=
    S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx))
  unfold endMetric4 pullbackSym2_4
  rw [hJ_eq, stationaryEndMap4_stationaryFlow4, exteriorMetric_stationaryFlow4_eq S s hx_Ω]

lemma contDiffOn_endMetric4_entry
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endMetric4 S z a b)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hmaps : MapsTo (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) (stationaryCylinder4 S.toExterior.Ω₃) :=
    fun _ hz => S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
  have hfn : (fun z => endMetric4 S z a b) =
      fun z => ∑ m : Fin 4, ∑ n : Fin 4,
        jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) z m a *
          S.toExterior.g (stationaryEndMap4 S.τ_end S.Φ_end z) m n *
          jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) z n b := by
    ext z; exact pullbackSym2_4_apply _ _ z a b
  rw [hfn]
  refine ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ => ?_
  have hJm := contDiffOn_pderiv4_top a hU
    ((coordCLM4 m).contDiff.comp_contDiffOn (contDiffOn_stationaryEndMap4 S))
  have hJn := contDiffOn_pderiv4_top b hU
    ((coordCLM4 n).contDiff.comp_contDiffOn (contDiffOn_stationaryEndMap4 S))
  have hgm := (S.toExterior.vacuum.smooth m n).comp (contDiffOn_stationaryEndMap4 S) hmaps
  exact (hJm.mul hgm).mul hJn

lemma pderiv4_zero_endMetric4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end))
    (a b : Fin 4) :
    pderiv4 0 (fun z => endMetric4 S z a b) x_end = 0 := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hg_d : DifferentiableAt ℝ (fun z => endMetric4 S z a b) x_end :=
    (((contDiffOn_endMetric4_entry S a b).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hg_f : HasFDerivAt (fun z => endMetric4 S z a b)
      (fderiv ℝ (fun z => endMetric4 S z a b) x_end) (x_end + (0 : ℝ) • basisVec4 0) := by
    rw [zero_smul, add_zero]; exact hg_d.hasFDerivAt
  have hd1 := hg_f.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x_end 0 0)
  have hfn : ((fun z => endMetric4 S z a b) ∘ fun t : ℝ => x_end + t • basisVec4 0) =
      fun _ : ℝ => endMetric4 S x_end a b := by
    ext t; dsimp only [Function.comp_def]
    have hst : x_end + t • basisVec4 0 = stationaryFlow4 t x_end := by
      ext μ; refine Fin.cases ?_ ?_ μ
      · simp [stationaryFlow4, spacetimePoint4, basisVec4_apply]
      · intro i; simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4_apply]
    rw [hst, endMetric4_stationaryFlow4 S t hx]
  rw [hfn] at hd1
  exact hd1.unique (hasDerivAt_const 0 (endMetric4 S x_end a b))

lemma pderiv4_zero_pderiv4_endMetric4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end))
    (μ a b : Fin 4) :
    pderiv4 0 (pderiv4 μ (fun z => endMetric4 S z a b)) x_end = 0 := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hcd2 : ContDiffAt ℝ 2 (fun z => endMetric4 S z a b) x_end :=
    ((contDiffOn_endMetric4_entry S a b).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  rw [pderiv4_comm 0 μ hcd2]
  have hev : pderiv4 0 (fun z => endMetric4 S z a b) =ᶠ[nhds x_end] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact pderiv4_zero_endMetric4 S hz a b
  rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]

lemma endKillingVec4_stationaryFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (s : ℝ) {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    endKillingVec4 S A (stationaryFlow4 s x_end) = endKillingVec4 S A x_end := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hsx : stationaryFlow4 s x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (stationaryFlow4 s x_end) ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_stationaryFlow4_eq]
  have hst_d : ∀ w : Vec4, DifferentiableAt ℝ (stationaryFlow4 s) w := fun w =>
    ((contDiff_stationaryFlow4_top s).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hΨ_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) x_end :=
    (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_s_d : DifferentiableAt ℝ (stationaryEndMap4 S.τ_end S.Φ_end) (stationaryFlow4 s x_end) :=
    (((contDiffOn_stationaryEndMap4 S).contDiffAt (hU.mem_nhds hsx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hJ_eq : jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) (stationaryFlow4 s x_end) =
      jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) x_end := by
    have h1 := jacobianMat4_comp hΨ_s_d (hst_d x_end)
    rw [jacobianMat4_stationaryFlow4, Matrix.mul_one] at h1
    have h2 := jacobianMat4_comp (hst_d (stationaryEndMap4 S.τ_end S.Φ_end x_end)) hΨ_d
    rw [jacobianMat4_stationaryFlow4, Matrix.one_mul] at h2
    have hcomm : stationaryEndMap4 S.τ_end S.Φ_end ∘ stationaryFlow4 s =
        stationaryFlow4 s ∘ stationaryEndMap4 S.τ_end S.Φ_end := by
      ext w μ; exact congr_fun (stationaryEndMap4_stationaryFlow4 S s w) μ
    rw [← h1, hcomm, h2]
  have hx_E : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈ S.toExterior.exteriorDomain :=
    S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx)
  rw [endKillingVec4_eq_inv_jacobian_mulVec S A hsx,
      endKillingVec4_eq_inv_jacobian_mulVec S A hx,
      hJ_eq, stationaryEndMap4_stationaryFlow4,
      exteriorKilling_stationaryFlow4_eq S A s hx_E]

lemma endKillingVec4_eq_spacetimePoint4_zero
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    endKillingVec4 S A x_end =
      endKillingVec4 S A (spacetimePoint4 0 (spatialProj4 x_end)) := by
  have hx_eq : x_end = stationaryFlow4 (x_end 0) (spacetimePoint4 0 (spatialProj4 x_end)) := by
    ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have h0_mem : spacetimePoint4 0 (spatialProj4 x_end) ∈
      stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (spacetimePoint4 0 (spatialProj4 x_end)) ∈ exteriorBall3 S.R_end
    rw [spatialProj4_spacetimePoint4]
    exact hx
  conv_lhs => rw [hx_eq]
  exact endKillingVec4_stationaryFlow4 S A (x_end 0) h0_mem

lemma pderiv4_zero_endKillingVec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end))
    (μ : Fin 4) :
    pderiv4 0 (fun z => endKillingVec4 S A z μ) x_end = 0 := by
  have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hZ_d : DifferentiableAt ℝ (fun z => endKillingVec4 S A z μ) x_end :=
    ((((isKillingField4_endKillingVec4 S A).smooth μ).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hZ_f : HasFDerivAt (fun z => endKillingVec4 S A z μ)
      (fderiv ℝ (fun z => endKillingVec4 S A z μ) x_end) (x_end + (0 : ℝ) • basisVec4 0) := by
    rw [zero_smul, add_zero]; exact hZ_d.hasFDerivAt
  have hd1 := hZ_f.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x_end 0 0)
  have hfn : ((fun z => endKillingVec4 S A z μ) ∘ fun t : ℝ => x_end + t • basisVec4 0) =
      fun _ : ℝ => endKillingVec4 S A x_end μ := by
    ext t; dsimp only [Function.comp_def]
    have hst : x_end + t • basisVec4 0 = stationaryFlow4 t x_end := by
      ext ν; refine Fin.cases ?_ ?_ ν
      · simp [stationaryFlow4, spacetimePoint4, basisVec4_apply]
      · intro i; simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4_apply]
    rw [hst, endKillingVec4_stationaryFlow4 S A t hx]
  rw [hfn] at hd1
  exact hd1.unique (hasDerivAt_const 0 (endKillingVec4 S A x_end μ))

lemma hasDerivAt_exteriorFlow_at
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ₀ : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) :
    HasDerivAt (fun θ : ℝ => A.Φ θ x) (A.Z (A.Φ θ₀ x)) θ₀ := by
  have hΦx : A.Φ θ₀ x ∈ S.toExterior.exteriorDomain :=
    A.periodic_flow.flow_maps θ₀ x hx
  have hcoord : ∀ μ : Fin 4,
      HasDerivAt (fun θ : ℝ => A.Φ θ x μ) (A.Z (A.Φ θ₀ x) μ) θ₀ := by
    intro μ
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => A.Φ τ (A.Φ θ₀ x) μ) :=
      (A.periodic_flow.flow_smooth μ).comp_contDiff
        (contDiff_id.prodMk contDiff_const) fun τ => ⟨trivial, hΦx⟩
    have hd0 : HasDerivAt (fun τ : ℝ => A.Φ τ (A.Φ θ₀ x) μ) (A.Z (A.Φ θ₀ x) μ) 0 := by
      rw [← A.periodic_flow.flow_generator (A.Φ θ₀ x) hΦx μ]
      exact ((hcd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
    let sh : ℝ → ℝ := fun θ => θ - θ₀
    have hsh_0 : sh θ₀ = 0 := sub_self θ₀
    have hsh_d : HasDerivAt sh 1 θ₀ := by
      simpa [sh] using (hasDerivAt_id θ₀).sub_const θ₀
    have hd0' : HasDerivAt (fun τ : ℝ => A.Φ τ (A.Φ θ₀ x) μ)
        (A.Z (A.Φ θ₀ x) μ) (sh θ₀) := by
      rwa [hsh_0]
    have hcomp : HasDerivAt (fun θ : ℝ => A.Φ (θ - θ₀) (A.Φ θ₀ x) μ)
        (A.Z (A.Φ θ₀ x) μ) θ₀ := by
      simpa only [Function.comp_def, sh, mul_one] using hd0'.comp θ₀ hsh_d
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [← A.periodic_flow.flow_add (θ - θ₀) θ₀ x hx, sub_add_cancel]
  have hsum : HasDerivAt (fun θ : ℝ => ∑ μ : Fin 4, (A.Φ θ x μ) • basisVec4 μ)
      (∑ μ : Fin 4, (A.Z (A.Φ θ₀ x) μ) • basisVec4 μ) θ₀ :=
    HasDerivAt.fun_sum fun μ _ => (hcoord μ).smul_const (basisVec4 μ)
  have hf : (fun θ : ℝ => ∑ μ : Fin 4, (A.Φ θ x μ) • basisVec4 μ) = fun θ => A.Φ θ x := by
    ext θ ν; simp [Finset.sum_apply, basisVec4_apply]
  have hw : (∑ μ : Fin 4, (A.Z (A.Φ θ₀ x) μ) • basisVec4 μ) = A.Z (A.Φ θ₀ x) := by
    ext ν; simp [Finset.sum_apply, basisVec4_apply]
  rwa [hf, hw] at hsum

lemma hasDerivAt_endKillingFlow4_at
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ₀ : ℝ) {x_end : Vec4} (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end))
    (hstay : exteriorSpatialFlow3 S A θ₀ (S.Φ_end (spatialProj4 x_end)) ∈ S.Q_end) :
    HasDerivAt (fun θ : ℝ => endKillingFlow4 S A θ x_end)
      (endKillingVec4 S A (endKillingFlow4 S A θ₀ x_end)) θ₀ := by
  let x := stationaryEndMap4 S.τ_end S.Φ_end x_end
  have hxE : x ∈ S.toExterior.exteriorDomain :=
    S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx)
  have hsp_x : spatialProj4 x = S.Φ_end (spatialProj4 x_end) := by
    unfold x stationaryEndMap4; exact spatialProj4_spacetimePoint4 _ _
  have hΦx_Qend : A.Φ θ₀ x ∈ stationaryCylinder4 S.Q_end := by
    change spatialProj4 (A.Φ θ₀ x) ∈ S.Q_end
    rw [spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ₀ hxE, hsp_x]
    exact hstay
  have hV : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4 S.Q_end_open
  have hΨinv_d : DifferentiableAt ℝ (stationaryEndInv4 S) (A.Φ θ₀ x) :=
    (((contDiffOn_stationaryEndInv4 S).contDiffAt (hV.mem_nhds hΦx_Qend)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hd_comp := hΨinv_d.hasFDerivAt.comp_hasDerivAt θ₀ (hasDerivAt_exteriorFlow_at S A θ₀ hxE)
  have hvec_eq :
      fderiv ℝ (stationaryEndInv4 S) (A.Φ θ₀ x) (A.Z (A.Φ θ₀ x)) =
        endKillingVec4 S A (endKillingFlow4 S A θ₀ x_end) := by
    unfold endKillingVec4 endKillingFlow4
    dsimp only
    rw [stationaryEndMap4_right_inv S hΦx_Qend]
  rwa [hvec_eq] at hd_comp

/-- Orbit integral of `Z_end^0` over `[0, 2π]` vanishes identically along every outer `A.Φ`-orbit
remaining inside `S.Q_end`. -/
lemma endKillingVec4_zero_orbit_integral_eq_zero
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end)
    (hstay : ∀ θ : ℝ, exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      endKillingVec4 S A
        (spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)))) 0) = 0 := by
  let x_end : Vec4 := spacetimePoint4 0 y
  have hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 x_end ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_spacetimePoint4]
  have hsp : spatialProj4 x_end = y := spatialProj4_spacetimePoint4 0 y
  have hfn_eq : ∀ θ : ℝ,
      endKillingVec4 S A
        (spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)))) 0 =
      endKillingVec4 S A (endKillingFlow4 S A θ x_end) 0 := by
    intro θ
    have hxE : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈ S.toExterior.exteriorDomain :=
      S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx)
    have hsp_flow :
        spatialProj4 (endKillingFlow4 S A θ x_end) =
          S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)) := by
      unfold endKillingFlow4 stationaryEndInv4
      rw [spatialProj4_spacetimePoint4,
          spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ hxE]
      unfold stationaryEndMap4
      rw [spatialProj4_spacetimePoint4, hsp]
    have hmem : endKillingFlow4 S A θ x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
      change spatialProj4 (endKillingFlow4 S A θ x_end) ∈ exteriorBall3 S.R_end
      rw [hsp_flow]
      exact S.Φ_end_inv_maps (hstay θ)
    rw [endKillingVec4_eq_spacetimePoint4_zero S A hmem, hsp_flow]
  have hhd : ∀ θ : ℝ,
      HasDerivAt (fun τ : ℝ => endKillingFlow4 S A τ x_end 0)
        (endKillingVec4 S A
          (spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)))) 0) θ := by
    intro θ
    rw [hfn_eq θ]
    have hstay' : exteriorSpatialFlow3 S A θ (S.Φ_end (spatialProj4 x_end)) ∈ S.Q_end := by
      rw [hsp]; exact hstay θ
    exact (coordCLM4 0).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_endKillingFlow4_at S A θ hx hstay')
  have hcont_d : Continuous (fun θ : ℝ =>
      endKillingVec4 S A
        (spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)))) 0) := by
    have h1 : Continuous (fun θ : ℝ => exteriorSpatialFlow3 S A θ (S.Φ_end y)) :=
      (contDiffOn_exteriorSpatialFlow3 S A).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const)
        fun θ => ⟨trivial, S.Q_end_sub_Q (S.Φ_end_maps hy)⟩
    have h2 : Continuous (fun θ : ℝ => S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y))) :=
      (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.comp_continuous h1 hstay
    have h3 : Continuous (fun θ : ℝ =>
        spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y)))) :=
      continuous_pi fun μ => Fin.cases continuous_const (fun i => (continuous_apply i).comp h2) μ
    exact ((isKillingField4_endKillingVec4 S A).smooth 0).continuousOn.comp_continuous h3
      fun θ => by
        change spatialProj4 (spacetimePoint4 0 _) ∈ exteriorBall3 S.R_end
        rw [spatialProj4_spacetimePoint4]
        exact S.Φ_end_inv_maps (hstay θ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hhd θ) (hcont_d.intervalIntegrable 0 (2 * Real.pi))
  rw [hftc]
  have hxE : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈ S.toExterior.exteriorDomain :=
    S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx)
  have h0 : endKillingFlow4 S A 0 x_end = x_end := by
    unfold endKillingFlow4
    rw [A.periodic_flow.flow_zero _ hxE, stationaryEndInv4_left_inv S hx]
  have h2pi : endKillingFlow4 S A (2 * Real.pi) x_end = x_end := by
    unfold endKillingFlow4
    rw [A.periodic_flow.flow_period _ hxE, stationaryEndInv4_left_inv S hx]
  rw [h0, h2pi, sub_self]
/-- Outer radius `R_af = max (S.R_end + 1) (16 * S.C_af + 1)` beyond which `S.C_af / ‖y‖ ≤ 1 / 16`
so `endMetric4 S` is within `1 / 16` entrywise of `minkowskiMat4`. -/
def asymptoticKillingRadius (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) : ℝ :=
  max (S.R_end + 1) (16 * S.C_af + 1)

lemma asymptoticKillingRadius_gt_R_end
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    S.R_end < asymptoticKillingRadius S := by
  unfold asymptoticKillingRadius
  linarith [le_max_left (S.R_end + 1) (16 * S.C_af + 1)]

lemma asymptoticKillingRadius_ge_one
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    (1 : ℝ) ≤ asymptoticKillingRadius S := by
  unfold asymptoticKillingRadius
  linarith [S.R_end_pos, le_max_left (S.R_end + 1) (16 * S.C_af + 1)]

/-- `O(r⁻²)` algebraic bound on `∂_{k+1} Z_end^0` from the `(0, k+1)` Killing component
`lieDerivMetric4 Z_end g_end · 0 k.succ = 0` and `g_{0i} = O₂(r⁻²)`. -/
lemma pderiv1_endKillingVec4_zero_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4}
    (hr : asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end))
    (k : Fin 3) :
    let r := euclidNorm3 (spatialProj4 x_end)
    let Z := endKillingVec4 S A
    |pderiv4 k.succ (fun z => Z z 0) x_end| ≤
      2 * S.C_af *
        ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3 +
         (∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) / r ^ 2) := by
  intro r Z
  have hr_gt_end : S.R_end < r := lt_of_lt_of_le (asymptoticKillingRadius_gt_R_end S) hr
  have hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end ^ 2 < euclidNormSq3 (spatialProj4 x_end)
    have hsq : r ^ 2 = euclidNormSq3 (spatialProj4 x_end) := sq_euclidNorm3 _
    nlinarith [S.R_end_pos]
  have hr_pos : 0 < r := lt_trans S.R_end_pos hr_gt_end
  have hr16 : 16 * S.C_af + 1 ≤ r :=
    le_trans (le_max_right (S.R_end + 1) (16 * S.C_af + 1)) hr
  have hCaf_div : S.C_af / r ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [S.C_af_pos]
  have hdecay := S.asymptotic_flatness_decay x_end hx
  have hg00_abs : |endMetric4 S x_end 0 0 - (-1)| ≤ 1 / 16 :=
    le_trans (hdecay.1 0 0) hCaf_div
  have hg00_ge : (1 / 2 : ℝ) ≤ |endMetric4 S x_end 0 0| := by
    have hneg : endMetric4 S x_end 0 0 ≤ -(1 / 2 : ℝ) := by
      linarith [(abs_le.mp hg00_abs).2]
    rw [abs_of_neg (by linarith)]
    linarith
  have hkill := (isKillingField4_endKillingVec4 S A).killing x_end hx 0 k.succ
  unfold lieDerivMetric4 at hkill
  -- Simplify the three sums in `hkill` using `∂_0 g = 0` and `∂_0 Z = 0`:
  have hsum1 :
      (∑ μ : Fin 4, Z x_end μ * pderiv4 μ (fun z => endMetric4 S z 0 k.succ) x_end) =
        ∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end := by
    rw [Fin.sum_univ_succ, pderiv4_zero_endMetric4 S hx 0 k.succ, mul_zero, zero_add]
  have hsum2 :
      (∑ ρ : Fin 4, endMetric4 S x_end ρ k.succ * pderiv4 0 (fun z => Z z ρ) x_end) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [pderiv4_zero_endKillingVec4 S A hx ρ, mul_zero]
  have hsum3 :
      (∑ ρ : Fin 4, endMetric4 S x_end 0 ρ * pderiv4 k.succ (fun z => Z z ρ) x_end) =
        endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => Z z 0) x_end +
        ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end := by
    rw [Fin.sum_univ_succ]
  rw [hsum1, hsum2, add_zero, hsum3] at hkill
  have heq :
      endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => Z z 0) x_end =
        -(∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end +
          ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end) := by
    linarith
  have habs_lhs :
      (1 / 2 : ℝ) * |pderiv4 k.succ (fun z => Z z 0) x_end| ≤
        |endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => Z z 0) x_end| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg00_ge (abs_nonneg _)
  have hb1 :
      |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end| ≤
        S.C_af * ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3) := by
    calc |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end|
        ≤ ∑ m : Fin 3, |Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 3, |Z x_end m.succ| * (S.C_af / r ^ 3) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdecay.2.2.2.1 m k) (abs_nonneg _)
      _ = S.C_af * ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3) := by
          rw [← Finset.sum_mul]; ring
  have hb2 :
      |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end| ≤
        S.C_af * ((∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) / r ^ 2) := by
    calc |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end|
        ≤ ∑ i : Fin 3, |endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, (S.C_af / r ^ 2) * |pderiv4 k.succ (fun z => Z z i.succ) x_end| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hdecay.2.1 i) (abs_nonneg _)
      _ = S.C_af * ((∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) / r ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have habs_rhs :
      |endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => Z z 0) x_end| ≤
        S.C_af * ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3 +
          (∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) / r ^ 2) := by
    rw [heq, abs_neg]
    calc |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end +
          ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end|
        ≤ |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z 0 k.succ) x_end| +
          |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * pderiv4 k.succ (fun z => Z z i.succ) x_end| :=
          abs_add_le _ _
      _ ≤ _ := by linarith [hb1, hb2]
  linarith

/-- Spatial skew-symmetry defect bound on `∂_{i+1} Z_end^{k+1} + ∂_{k+1} Z_end^{i+1}` from the
`(i+1, k+1)` Killing component `lieDerivMetric4 Z_end g_end · i.succ k.succ = 0`. -/
lemma pderiv1_endKillingVec4_symm_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4}
    (hr : asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end))
    (i k : Fin 3) :
    let r := euclidNorm3 (spatialProj4 x_end)
    let Z := endKillingVec4 S A
    |pderiv4 i.succ (fun z => Z z k.succ) x_end + pderiv4 k.succ (fun z => Z z i.succ) x_end| ≤
      S.C_af *
        ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 2 +
         (∑ ρ : Fin 4,
            (|pderiv4 i.succ (fun z => Z z ρ) x_end| +
             |pderiv4 k.succ (fun z => Z z ρ) x_end|)) / r) := by
  intro r Z
  have hr_gt_end : S.R_end < r := lt_of_lt_of_le (asymptoticKillingRadius_gt_R_end S) hr
  have hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end ^ 2 < euclidNormSq3 (spatialProj4 x_end)
    have hsq : r ^ 2 = euclidNormSq3 (spatialProj4 x_end) := sq_euclidNorm3 _
    nlinarith [S.R_end_pos]
  have hdecay := S.asymptotic_flatness_decay x_end hx
  have hkill := (isKillingField4_endKillingVec4 S A).killing x_end hx i.succ k.succ
  unfold lieDerivMetric4 at hkill
  have hsum1 :
      (∑ μ : Fin 4, Z x_end μ * pderiv4 μ (fun z => endMetric4 S z i.succ k.succ) x_end) =
        ∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end := by
    rw [Fin.sum_univ_succ, pderiv4_zero_endMetric4 S hx i.succ k.succ, mul_zero, zero_add]
  have hmink_k : ∀ ρ : Fin 4, minkowskiMat4 ρ k.succ = if ρ = k.succ then 1 else 0 := by
    intro ρ; fin_cases ρ <;> fin_cases k <;> rfl
  have hmink_i : ∀ ρ : Fin 4, minkowskiMat4 i.succ ρ = if ρ = i.succ then 1 else 0 := by
    intro ρ; fin_cases ρ <;> fin_cases i <;> rfl
  have hsplit2 :
      (∑ ρ : Fin 4, endMetric4 S x_end ρ k.succ * pderiv4 i.succ (fun z => Z z ρ) x_end) =
        pderiv4 i.succ (fun z => Z z k.succ) x_end +
        ∑ ρ : Fin 4, (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
          pderiv4 i.succ (fun z => Z z ρ) x_end := by
    have h1 : pderiv4 i.succ (fun z => Z z k.succ) x_end =
        ∑ ρ : Fin 4, minkowskiMat4 ρ k.succ * pderiv4 i.succ (fun z => Z z ρ) x_end := by
      simp [hmink_k]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hsplit3 :
      (∑ ρ : Fin 4, endMetric4 S x_end i.succ ρ * pderiv4 k.succ (fun z => Z z ρ) x_end) =
        pderiv4 k.succ (fun z => Z z i.succ) x_end +
        ∑ ρ : Fin 4, (endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
          pderiv4 k.succ (fun z => Z z ρ) x_end := by
    have h1 : pderiv4 k.succ (fun z => Z z i.succ) x_end =
        ∑ ρ : Fin 4, minkowskiMat4 i.succ ρ * pderiv4 k.succ (fun z => Z z ρ) x_end := by
      simp [hmink_i]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsum1, hsplit2, hsplit3] at hkill
  have heq :
      pderiv4 i.succ (fun z => Z z k.succ) x_end + pderiv4 k.succ (fun z => Z z i.succ) x_end =
        -((∑ m : Fin 3,
            Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end) +
          (∑ ρ : Fin 4,
            (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
              pderiv4 i.succ (fun z => Z z ρ) x_end) +
          (∑ ρ : Fin 4,
            (endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
              pderiv4 k.succ (fun z => Z z ρ) x_end)) := by
    linarith
  rw [heq, abs_neg]
  have hb1 :
      |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end| ≤
        S.C_af * ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 2) := by
    calc |∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end|
        ≤ ∑ m : Fin 3, |Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 3, |Z x_end m.succ| * (S.C_af / r ^ 2) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdecay.2.2.1 m i.succ k.succ) (abs_nonneg _)
      _ = S.C_af * ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 2) := by
          rw [← Finset.sum_mul]; ring
  have hb2 :
      |∑ ρ : Fin 4, (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
          pderiv4 i.succ (fun z => Z z ρ) x_end| ≤
        (S.C_af / r) * ∑ ρ : Fin 4, |pderiv4 i.succ (fun z => Z z ρ) x_end| := by
    calc |∑ ρ : Fin 4, (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
            pderiv4 i.succ (fun z => Z z ρ) x_end|
        ≤ ∑ ρ : Fin 4, |(endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
            pderiv4 i.succ (fun z => Z z ρ) x_end| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : Fin 4, (S.C_af / r) * |pderiv4 i.succ (fun z => Z z ρ) x_end| := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hdecay.1 ρ k.succ) (abs_nonneg _)
      _ = (S.C_af / r) * ∑ ρ : Fin 4, |pderiv4 i.succ (fun z => Z z ρ) x_end| := by
          rw [← Finset.mul_sum]
  have hb3 :
      |∑ ρ : Fin 4, (endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
          pderiv4 k.succ (fun z => Z z ρ) x_end| ≤
        (S.C_af / r) * ∑ ρ : Fin 4, |pderiv4 k.succ (fun z => Z z ρ) x_end| := by
    calc |∑ ρ : Fin 4, (endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
            pderiv4 k.succ (fun z => Z z ρ) x_end|
        ≤ ∑ ρ : Fin 4, |(endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
            pderiv4 k.succ (fun z => Z z ρ) x_end| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : Fin 4, (S.C_af / r) * |pderiv4 k.succ (fun z => Z z ρ) x_end| := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hdecay.1 i.succ ρ) (abs_nonneg _)
      _ = (S.C_af / r) * ∑ ρ : Fin 4, |pderiv4 k.succ (fun z => Z z ρ) x_end| := by
          rw [← Finset.mul_sum]
  have hsum_add :
      (S.C_af / r) * (∑ ρ : Fin 4, |pderiv4 i.succ (fun z => Z z ρ) x_end|) +
      (S.C_af / r) * (∑ ρ : Fin 4, |pderiv4 k.succ (fun z => Z z ρ) x_end|) =
        S.C_af * ((∑ ρ : Fin 4,
          (|pderiv4 i.succ (fun z => Z z ρ) x_end| +
           |pderiv4 k.succ (fun z => Z z ρ) x_end|)) / r) := by
    rw [Finset.sum_add_distrib]; ring
  have htri1 := abs_add_le
    ((∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end) +
      (∑ ρ : Fin 4, (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
        pderiv4 i.succ (fun z => Z z ρ) x_end))
    (∑ ρ : Fin 4, (endMetric4 S x_end i.succ ρ - minkowskiMat4 i.succ ρ) *
      pderiv4 k.succ (fun z => Z z ρ) x_end)
  have htri2 := abs_add_le
    (∑ m : Fin 3, Z x_end m.succ * pderiv4 m.succ (fun z => endMetric4 S z i.succ k.succ) x_end)
    (∑ ρ : Fin 4, (endMetric4 S x_end ρ k.succ - minkowskiMat4 ρ k.succ) *
      pderiv4 i.succ (fun z => Z z ρ) x_end)
  linarith

/-- Coordinate Killing second-derivative decay bound
`∑_ρ |∂_{j+1} ∂_{k+1} Z_end^ρ| ≤ 24 C_af (r⁻³ ∑_m |Z_end^{m+1}| + r⁻² ∑_{l,ρ} |∂_{l+1} Z_end^ρ|)`
derived directly from `∂_{j+1} L_{k+1, γ} + ∂_{k+1} L_{j+1, γ} - ∂_γ L_{j+1, k+1} = 0` and
`g_end = η + O₂(r⁻¹)`. -/
lemma pderiv2_endKillingVec4_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x_end : Vec4}
    (hr : asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end))
    (j k : Fin 3) :
    let r := euclidNorm3 (spatialProj4 x_end)
    let Z := endKillingVec4 S A
    (∑ ρ : Fin 4, |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) x_end|) ≤
      24 * S.C_af *
        ((∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3 +
         (∑ l : Fin 3, ∑ ρ : Fin 4, |pderiv4 l.succ (fun z => Z z ρ) x_end|) / r ^ 2) := by
  intro r Z
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hr_gt_end : S.R_end < r := lt_of_lt_of_le (asymptoticKillingRadius_gt_R_end S) hr
  have hx : x_end ∈ U := by
    change S.R_end ^ 2 < euclidNormSq3 (spatialProj4 x_end)
    have hsq : r ^ 2 = euclidNormSq3 (spatialProj4 x_end) := sq_euclidNorm3 _
    nlinarith [S.R_end_pos]
  have hr_pos : 0 < r := lt_trans S.R_end_pos hr_gt_end
  have hr16 : 16 * S.C_af + 1 ≤ r :=
    le_trans (le_max_right (S.R_end + 1) (16 * S.C_af + 1)) hr
  have hCaf_div : S.C_af / r ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [S.C_af_pos]
  let g := endMetric4 S
  have hZ_kill := isKillingField4_endKillingVec4 S A
  have hg_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U := by
    intro a b
    have hmaps : MapsTo (stationaryEndMap4 S.τ_end S.Φ_end) U
        (stationaryCylinder4 S.toExterior.Ω₃) :=
      fun _ hz => S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
    have hfn : (fun z => g z a b) =
        fun z => ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) z m a *
            S.toExterior.g (stationaryEndMap4 S.τ_end S.Φ_end z) m n *
            jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) z n b := by
      ext z; exact pullbackSym2_4_apply _ _ z a b
    rw [hfn]
    refine ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ => ?_
    have hJm := contDiffOn_pderiv4_top a hU
      ((coordCLM4 m).contDiff.comp_contDiffOn (contDiffOn_stationaryEndMap4 S))
    have hJn := contDiffOn_pderiv4_top b hU
      ((coordCLM4 n).contDiff.comp_contDiffOn (contDiffOn_stationaryEndMap4 S))
    have hgm := (S.toExterior.vacuum.smooth m n).comp (contDiffOn_stationaryEndMap4 S) hmaps
    exact (hJm.mul hgm).mul hJn
  have hg_symm : ∀ a b : Fin 4, g x_end a b = g x_end b a := by
    intro a b
    have hx_Ω : stationaryEndMap4 S.τ_end S.Φ_end x_end ∈ stationaryCylinder4 S.toExterior.Ω₃ :=
      S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx))
    have hsym : (g x_end).IsSymm :=
      isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hx_Ω).symm
    have h := congr_fun (congr_fun hsym b) a
    simpa [Matrix.transpose_apply] using h
  -- Smoothness / differentiability at `x_end`:
  have hZ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => Z z ρ) x_end := fun ρ =>
    (((hZ_kill.smooth ρ).contDiffAt (hU.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpZ_d : ∀ u ρ : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => Z z ρ)) x_end :=
    fun u ρ =>
      (((contDiffOn_pderiv4_top u hU (hZ_kill.smooth ρ)).contDiffAt (hU.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hg_d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x_end := fun a b =>
    (((hg_cd a b).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hpg_d : ∀ u a b : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => g z a b)) x_end :=
    fun u a b =>
      (((contDiffOn_pderiv4_top u hU (hg_cd a b)).contDiffAt (hU.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hpZ_comm : ∀ u v ρ : Fin 4,
      pderiv4 u (pderiv4 v (fun z => Z z ρ)) x_end =
        pderiv4 v (pderiv4 u (fun z => Z z ρ)) x_end := fun u v ρ =>
    pderiv4_comm u v (((hZ_kill.smooth ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
  let S_Z : ℝ := ∑ m : Fin 3, |Z x_end m.succ|
  let S_DZ : ℝ := ∑ l : Fin 3, ∑ ρ : Fin 4, |pderiv4 l.succ (fun z => Z z ρ) x_end|
  have hS_Z_nn : 0 ≤ S_Z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS_DZ_nn : 0 ≤ S_DZ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdecay := S.asymptotic_flatness_decay x_end hx
  -- Uniform helper bounds for arbitrary `α ∈ Fin 4` (using `∂_0 g = 0` and `∂_0 Z = 0`):
  have hpg_le : ∀ (α a b : Fin 4), |pderiv4 α (fun z => g z a b) x_end| ≤ S.C_af / r ^ 2 := by
    intro α a b
    refine Fin.cases ?_ ?_ α
    · rw [pderiv4_zero_endMetric4 S hx a b, abs_zero]
      positivity [S.C_af_pos]
    · intro l; exact hdecay.2.2.1 l a b
  have hp2g_le : ∀ (α : Fin 4) (m : Fin 3) (a b : Fin 4),
      |pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end| ≤ S.C_af / r ^ 3 := by
    intro α m a b
    refine Fin.cases ?_ ?_ α
    · rw [pderiv4_zero_pderiv4_endMetric4 S hx m.succ a b, abs_zero]
      positivity [S.C_af_pos]
    · intro l; exact hdecay.2.2.2.2.1 l m a b
  have hpZ_sum4_le : ∀ α : Fin 4,
      (∑ ρ : Fin 4, |pderiv4 α (fun z => Z z ρ) x_end|) ≤ S_DZ := by
    intro α
    refine Fin.cases ?_ ?_ α
    · have h0 : (∑ ρ : Fin 4, |pderiv4 0 (fun z => Z z ρ) x_end|) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        rw [pderiv4_zero_endKillingVec4 S A hx ρ, abs_zero]
      rw [h0]; exact hS_DZ_nn
    · intro l
      exact Finset.single_le_sum
        (f := fun l' : Fin 3 => ∑ ρ : Fin 4, |pderiv4 l'.succ (fun z => Z z ρ) x_end|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hpZ_sum3_le : ∀ α : Fin 4,
      (∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end|) ≤ S_DZ := by
    intro α
    calc (∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end|)
        ≤ |pderiv4 α (fun z => Z z 0) x_end| +
          ∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end| :=
          le_add_of_nonneg_left (abs_nonneg _)
      _ = ∑ ρ : Fin 4, |pderiv4 α (fun z => Z z ρ) x_end| :=
          (Fin.sum_univ_succ (fun ρ : Fin 4 => |pderiv4 α (fun z => Z z ρ) x_end|)).symm
      _ ≤ S_DZ := hpZ_sum4_le α
  -- Derivative formula for `pderiv4 α (fun z => lieDerivMetric4 Z g z a b) x_end = 0`:
  have hp_lie_zero : ∀ α a b : Fin 4,
      (∑ m : Fin 3,
        (pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end +
         Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end)) +
      (∑ ρ : Fin 4,
        (pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end +
         g x_end ρ b * pderiv4 α (pderiv4 a (fun z => Z z ρ)) x_end)) +
      (∑ ρ : Fin 4,
        (pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end +
         g x_end a ρ * pderiv4 α (pderiv4 b (fun z => Z z ρ)) x_end)) = 0 := by
    intro α a b
    let L_ab : Vec4 → ℝ := fun z =>
      (∑ m : Fin 3, Z z m.succ * pderiv4 m.succ (fun w => g w a b) z) +
      (∑ ρ : Fin 4, g z ρ b * pderiv4 a (fun w => Z w ρ) z) +
      (∑ ρ : Fin 4, g z a ρ * pderiv4 b (fun w => Z w ρ) z)
    have hev0 : L_ab =ᶠ[nhds x_end] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hk := hZ_kill.killing z hz a b
      unfold lieDerivMetric4 at hk
      rw [Fin.sum_univ_succ, pderiv4_zero_endMetric4 S hz a b, mul_zero, zero_add] at hk
      exact hk
    have hp0 : pderiv4 α L_ab x_end = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev0 α, pderiv4_const]
    let s1 : Vec4 → ℝ := fun z => ∑ m : Fin 3, Z z m.succ * pderiv4 m.succ (fun w => g w a b) z
    let s2 : Vec4 → ℝ := fun z => ∑ ρ : Fin 4, g z ρ b * pderiv4 a (fun w => Z w ρ) z
    let s3 : Vec4 → ℝ := fun z => ∑ ρ : Fin 4, g z a ρ * pderiv4 b (fun w => Z w ρ) z
    have hd1 : DifferentiableAt ℝ s1 x_end :=
      DifferentiableAt.fun_sum fun m _ => (hZ_d m.succ).fun_mul (hpg_d m.succ a b)
    have hd2 : DifferentiableAt ℝ s2 x_end :=
      DifferentiableAt.fun_sum fun ρ _ => (hg_d ρ b).fun_mul (hpZ_d a ρ)
    have hd3 : DifferentiableAt ℝ s3 x_end :=
      DifferentiableAt.fun_sum fun ρ _ => (hg_d a ρ).fun_mul (hpZ_d b ρ)
    change pderiv4 α (fun z => (s1 z + s2 z) + s3 z) x_end = 0 at hp0
    rw [pderiv4_add (hd1.fun_add hd2) hd3 α, pderiv4_add hd1 hd2 α] at hp0
    have hs1 : pderiv4 α s1 x_end =
        ∑ m : Fin 3,
          (pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end +
           Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end) := by
      dsimp [s1]
      rw [pderiv4_sum Finset.univ (fun m _ => (hZ_d m.succ).fun_mul (hpg_d m.succ a b)) α]
      exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hZ_d m.succ) (hpg_d m.succ a b) α
    have hs2 : pderiv4 α s2 x_end =
        ∑ ρ : Fin 4,
          (pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end +
           g x_end ρ b * pderiv4 α (pderiv4 a (fun z => Z z ρ)) x_end) := by
      dsimp [s2]
      rw [pderiv4_sum Finset.univ (fun ρ _ => (hg_d ρ b).fun_mul (hpZ_d a ρ)) α]
      exact Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hg_d ρ b) (hpZ_d a ρ) α
    have hs3 : pderiv4 α s3 x_end =
        ∑ ρ : Fin 4,
          (pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end +
           g x_end a ρ * pderiv4 α (pderiv4 b (fun z => Z z ρ)) x_end) := by
      dsimp [s3]
      rw [pderiv4_sum Finset.univ (fun ρ _ => (hg_d a ρ).fun_mul (hpZ_d b ρ)) α]
      exact Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hg_d a ρ) (hpZ_d b ρ) α
    rwa [hs1, hs2, hs3] at hp0
  let v : Fin 4 → ℝ := fun ρ => pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) x_end
  -- Bound `|∑_ρ g_{ργ} v_ρ|` for each `γ : Fin 4`:
  have hgv_le : ∀ γ : Fin 4,
      |∑ ρ : Fin 4, g x_end ρ γ * v ρ| ≤
        (9 / 2) * S.C_af * (S_Z / r ^ 3 + S_DZ / r ^ 2) := by
    intro γ
    have h1 := hp_lie_zero j.succ k.succ γ
    have h2 := hp_lie_zero k.succ j.succ γ
    have h3 := hp_lie_zero γ j.succ k.succ
    simp only [Finset.sum_add_distrib] at h1 h2 h3
    -- Cancel the mixed second-derivative sums using symmetry of `g x_end` and `pderiv4_comm`:
    have hc_jk :
        (∑ ρ : Fin 4, g x_end ρ γ * pderiv4 k.succ (pderiv4 j.succ (fun z => Z z ρ)) x_end) =
          ∑ ρ : Fin 4, g x_end ρ γ * v ρ :=
      Finset.sum_congr rfl fun ρ _ => by dsimp [v]; rw [hpZ_comm k.succ j.succ ρ]
    have hc_kγ :
        (∑ ρ : Fin 4, g x_end k.succ ρ * pderiv4 j.succ (pderiv4 γ (fun z => Z z ρ)) x_end) =
          ∑ ρ : Fin 4, g x_end ρ k.succ * pderiv4 γ (pderiv4 j.succ (fun z => Z z ρ)) x_end :=
      Finset.sum_congr rfl fun ρ _ => by rw [hg_symm k.succ ρ, hpZ_comm j.succ γ ρ]
    have hc_jγ :
        (∑ ρ : Fin 4, g x_end j.succ ρ * pderiv4 k.succ (pderiv4 γ (fun z => Z z ρ)) x_end) =
          ∑ ρ : Fin 4, g x_end j.succ ρ * pderiv4 γ (pderiv4 k.succ (fun z => Z z ρ)) x_end :=
      Finset.sum_congr rfl fun ρ _ => by rw [hpZ_comm k.succ γ ρ]
    rw [hc_kγ] at h1
    rw [hc_jk, hc_jγ] at h2
    -- Define the 3 lower-order remainder blocks `R1, R2, R3`:
    let R_a : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α a b =>
      (∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end) +
      (∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end) +
      (∑ ρ : Fin 4, pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end) +
      (∑ ρ : Fin 4, pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end)
    have hRa_le : ∀ α a b : Fin 4,
        |R_a α a b| ≤ S.C_af * (S_Z / r ^ 3 + 3 * (S_DZ / r ^ 2)) := by
      intro α a b
      have hb_1 :
          |∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end *
              pderiv4 m.succ (fun z => g z a b) x_end| ≤
            S.C_af * (S_DZ / r ^ 2) := by
        calc |∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end *
                pderiv4 m.succ (fun z => g z a b) x_end|
            ≤ ∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end *
                pderiv4 m.succ (fun z => g z a b) x_end| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end| * (S.C_af / r ^ 2) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hpg_le m.succ a b) (abs_nonneg _)
          _ = (∑ m : Fin 3, |pderiv4 α (fun z => Z z m.succ) x_end|) * (S.C_af / r ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ S_DZ * (S.C_af / r ^ 2) :=
              mul_le_mul_of_nonneg_right (hpZ_sum3_le α) (by positivity [S.C_af_pos])
          _ = S.C_af * (S_DZ / r ^ 2) := by ring
      have hb_2 :
          |∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end| ≤
            S.C_af * (S_Z / r ^ 3) := by
        calc |∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end|
            ≤ ∑ m : Fin 3, |Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin 3, |Z x_end m.succ| * (S.C_af / r ^ 3) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hp2g_le α m a b) (abs_nonneg _)
          _ = S.C_af * (S_Z / r ^ 3) := by rw [← Finset.sum_mul]; ring
      have hb_3 :
          |∑ ρ : Fin 4, pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end| ≤
            S.C_af * (S_DZ / r ^ 2) := by
        calc |∑ ρ : Fin 4, pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end|
            ≤ ∑ ρ : Fin 4, |pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ρ : Fin 4, (S.C_af / r ^ 2) * |pderiv4 a (fun z => Z z ρ) x_end| := by
              refine Finset.sum_le_sum fun ρ _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hpg_le α ρ b) (abs_nonneg _)
          _ = (S.C_af / r ^ 2) * ∑ ρ : Fin 4, |pderiv4 a (fun z => Z z ρ) x_end| :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (S.C_af / r ^ 2) * S_DZ :=
              mul_le_mul_of_nonneg_left (hpZ_sum4_le a) (by positivity [S.C_af_pos])
          _ = S.C_af * (S_DZ / r ^ 2) := by ring
      have hb_4 :
          |∑ ρ : Fin 4, pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end| ≤
            S.C_af * (S_DZ / r ^ 2) := by
        calc |∑ ρ : Fin 4, pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end|
            ≤ ∑ ρ : Fin 4, |pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ρ : Fin 4, (S.C_af / r ^ 2) * |pderiv4 b (fun z => Z z ρ) x_end| := by
              refine Finset.sum_le_sum fun ρ _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hpg_le α a ρ) (abs_nonneg _)
          _ = (S.C_af / r ^ 2) * ∑ ρ : Fin 4, |pderiv4 b (fun z => Z z ρ) x_end| :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (S.C_af / r ^ 2) * S_DZ :=
              mul_le_mul_of_nonneg_left (hpZ_sum4_le b) (by positivity [S.C_af_pos])
          _ = S.C_af * (S_DZ / r ^ 2) := by ring
      dsimp [R_a]
      have ht1 := abs_add_le
        ((∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end) +
         (∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end) +
         (∑ ρ : Fin 4, pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end))
        (∑ ρ : Fin 4, pderiv4 α (fun z => g z a ρ) x_end * pderiv4 b (fun z => Z z ρ) x_end)
      have ht2 := abs_add_le
        ((∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end) +
         (∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end))
        (∑ ρ : Fin 4, pderiv4 α (fun z => g z ρ b) x_end * pderiv4 a (fun z => Z z ρ) x_end)
      have ht3 := abs_add_le
        (∑ m : Fin 3, pderiv4 α (fun z => Z z m.succ) x_end * pderiv4 m.succ (fun z => g z a b) x_end)
        (∑ m : Fin 3, Z x_end m.succ * pderiv4 α (pderiv4 m.succ (fun z => g z a b)) x_end)
      linarith
    have hkoszul :
        2 * (∑ ρ : Fin 4, g x_end ρ γ * v ρ) =
          -(R_a j.succ k.succ γ + R_a k.succ j.succ γ - R_a γ j.succ k.succ) := by
      dsimp [R_a, v] at *
      linarith
    have habs2 :
        |2 * (∑ ρ : Fin 4, g x_end ρ γ * v ρ)| ≤
          9 * S.C_af * (S_Z / r ^ 3 + S_DZ / r ^ 2) := by
      rw [hkoszul, abs_neg]
      have htri_a := abs_sub (R_a j.succ k.succ γ + R_a k.succ j.succ γ) (R_a γ j.succ k.succ)
      have htri_b := abs_add_le (R_a j.succ k.succ γ) (R_a k.succ j.succ γ)
      have hnn_Z : 0 ≤ S.C_af * (S_Z / r ^ 3) := by positivity [S.C_af_pos]
      linarith [hRa_le j.succ k.succ γ, hRa_le k.succ j.succ γ, hRa_le γ j.succ k.succ]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2
    linarith
  -- Deduce `(3 / 4) ∑_γ |v_γ| ≤ ∑_γ |∑_ρ g_{ργ} v_ρ|` from `|g_{ργ} - η_{ργ}| ≤ 1 / 16`:
  have hv_each : ∀ γ : Fin 4,
      |v γ| ≤ |∑ ρ : Fin 4, g x_end ρ γ * v ρ| + (1 / 16) * ∑ ρ : Fin 4, |v ρ| := by
    intro γ
    have hη_abs : |minkowskiMat4 γ γ| = 1 := by
      fin_cases γ <;> norm_num [minkowskiMat4]
    have hη_off : ∀ ρ : Fin 4, ρ ≠ γ → minkowskiMat4 ρ γ = 0 := by
      intro ρ hne; fin_cases ρ <;> fin_cases γ <;> simp_all [minkowskiMat4]
    have hη_sum : ∑ ρ : Fin 4, minkowskiMat4 ρ γ * v ρ = minkowskiMat4 γ γ * v γ := by
      rw [Finset.sum_eq_single γ]
      · intro ρ _ hne; rw [hη_off ρ hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ γ) h
    have hv_eq : |v γ| = |∑ ρ : Fin 4, minkowskiMat4 ρ γ * v ρ| := by
      rw [hη_sum, abs_mul, hη_abs, one_mul]
    have hdecomp :
        (∑ ρ : Fin 4, minkowskiMat4 ρ γ * v ρ) =
          (∑ ρ : Fin 4, g x_end ρ γ * v ρ) -
          (∑ ρ : Fin 4, (g x_end ρ γ - minkowskiMat4 ρ γ) * v ρ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [hv_eq, hdecomp]
    calc |(∑ ρ : Fin 4, g x_end ρ γ * v ρ) -
            (∑ ρ : Fin 4, (g x_end ρ γ - minkowskiMat4 ρ γ) * v ρ)|
        ≤ |∑ ρ : Fin 4, g x_end ρ γ * v ρ| +
          |∑ ρ : Fin 4, (g x_end ρ γ - minkowskiMat4 ρ γ) * v ρ| := abs_sub _ _
      _ ≤ |∑ ρ : Fin 4, g x_end ρ γ * v ρ| +
          ∑ ρ : Fin 4, |(g x_end ρ γ - minkowskiMat4 ρ γ) * v ρ| :=
          add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ |∑ ρ : Fin 4, g x_end ρ γ * v ρ| +
          ∑ ρ : Fin 4, (1 / 16 : ℝ) * |v ρ| := by
          refine add_le_add_right (Finset.sum_le_sum fun ρ _ => ?_) _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_trans (hdecay.1 ρ γ) hCaf_div) (abs_nonneg _)
      _ = |∑ ρ : Fin 4, g x_end ρ γ * v ρ| + (1 / 16) * ∑ ρ : Fin 4, |v ρ| := by
          rw [← Finset.mul_sum]
  have hsum_v :
      (∑ γ : Fin 4, |v γ|) ≤
        (∑ γ : Fin 4, |∑ ρ : Fin 4, g x_end ρ γ * v ρ|) + (1 / 4) * ∑ ρ : Fin 4, |v ρ| := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun γ _ => hv_each γ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1 ⊢
    linarith
  have hsum_gv :
      (∑ γ : Fin 4, |∑ ρ : Fin 4, g x_end ρ γ * v ρ|) ≤
        18 * S.C_af * (S_Z / r ^ 3 + S_DZ / r ^ 2) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun γ _ => hgv_le γ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1
    linarith
  linarith

/-- Directional derivative of any smooth function `F` on `stationaryCylinder4 (exteriorBall3 S.R_end)`
along a spatial straight line `t ↦ spacetimePoint4 0 (y₀ + t • v)`. -/
lemma hasDerivAt_along_spatial_line4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (stationaryCylinder4 (exteriorBall3 S.R_end)))
    (y₀ v : Vec3) (t : ℝ)
    (ht : y₀ + t • v ∈ exteriorBall3 S.R_end) :
    HasDerivAt (fun τ : ℝ => F (spacetimePoint4 0 (y₀ + τ • v)))
      (∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + t • v))) t := by
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  let p : ℝ → Vec4 := fun τ => spacetimePoint4 0 (y₀ + τ • v)
  have hpt : p t ∈ U := by
    change spatialProj4 (p t) ∈ exteriorBall3 S.R_end
    simpa [p, spatialProj4_spacetimePoint4] using ht
  have hF_d : DifferentiableAt ℝ F (p t) :=
    ((hF.contDiffAt (hU.mem_nhds hpt)).of_le (by simp)).differentiableAt one_ne_zero
  have hp_coord : ∀ μ : Fin 4, HasDerivAt (fun τ : ℝ => p τ μ) (spacetimePoint4 0 v μ) t := by
    intro μ
    refine Fin.cases ?_ ?_ μ
    · exact hasDerivAt_const t (0 : ℝ)
    · intro k
      have h1 : HasDerivAt (fun τ : ℝ => y₀ k + τ * v k) (v k) t := by
        simpa using ((hasDerivAt_id t).mul_const (v k)).const_add (y₀ k)
      simpa [p, spacetimePoint4] using h1
  have hp_hd : HasDerivAt p (spacetimePoint4 0 v) t := by
    have hsum : HasDerivAt (fun τ : ℝ => ∑ μ : Fin 4, (p τ μ) • basisVec4 μ)
        (∑ μ : Fin 4, (spacetimePoint4 0 v μ) • basisVec4 μ) t :=
      HasDerivAt.fun_sum fun μ _ => (hp_coord μ).smul_const (basisVec4 μ)
    have hf : (fun τ : ℝ => ∑ μ : Fin 4, (p τ μ) • basisVec4 μ) = p := by
      ext τ ν; simp [Finset.sum_apply, basisVec4_apply]
    have hw : (∑ μ : Fin 4, (spacetimePoint4 0 v μ) • basisVec4 μ) = spacetimePoint4 0 v :=
      (vec4_eq_sum_basisVec4 (spacetimePoint4 0 v)).symm
    rwa [hf, hw] at hsum
  have hcomp := hF_d.hasFDerivAt.comp_hasDerivAt t hp_hd
  have hval : fderiv ℝ F (p t) (spacetimePoint4 0 v) =
      ∑ k : Fin 3, v k * pderiv4 k.succ F (p t) := by
    have hlin : fderiv ℝ F (p t) (spacetimePoint4 0 v) =
        ∑ μ : Fin 4, (spacetimePoint4 0 v μ) * (fderiv ℝ F (p t) (basisVec4 μ)) := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 (spacetimePoint4 0 v)]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hlin, Fin.sum_univ_succ]
    have h0 : spacetimePoint4 0 v 0 = 0 := rfl
    rw [h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => rfl
  rwa [hval] at hcomp

lemma pderiv4_stationary_inv_on_end4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {F : Vec4 → ℝ}
    (hstat : ∀ (s : ℝ), ∀ z ∈ stationaryCylinder4 (exteriorBall3 S.R_end),
      F (stationaryFlow4 s z) = F z)
    (μ : Fin 4) (s : ℝ) {x_end : Vec4}
    (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    pderiv4 μ F (stationaryFlow4 s x_end) = pderiv4 μ F x_end := by
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hshift_eq : ∀ z : Vec4, stationaryFlow4 s z = z + (spacetimePoint4 s 0) := by
    intro z; ext ν; refine Fin.cases ?_ ?_ ν
    · simp [stationaryFlow4, spacetimePoint4]
    · intro i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hev : (fun z => F (z + spacetimePoint4 s 0)) =ᶠ[nhds x_end] F := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [← hshift_eq z]
    exact hstat s z hz
  have hp1 : pderiv4 μ (fun z => F (z + spacetimePoint4 s 0)) x_end = pderiv4 μ F x_end :=
    pderiv4_eq_of_eventuallyEq hev μ
  rw [← hp1]
  unfold pderiv4
  rw [fderiv_comp_add_right (spacetimePoint4 s 0), ← hshift_eq x_end]

lemma pderiv4_eq_spacetimePoint4_zero_of_stationary_inv4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {F : Vec4 → ℝ}
    (hstat : ∀ (s : ℝ), ∀ z ∈ stationaryCylinder4 (exteriorBall3 S.R_end),
      F (stationaryFlow4 s z) = F z)
    (μ : Fin 4) {x_end : Vec4}
    (hx : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    pderiv4 μ F x_end = pderiv4 μ F (spacetimePoint4 0 (spatialProj4 x_end)) := by
  have hx_eq : x_end = stationaryFlow4 (x_end 0) (spacetimePoint4 0 (spatialProj4 x_end)) := by
    ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have h0_mem : spacetimePoint4 0 (spatialProj4 x_end) ∈
      stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (spacetimePoint4 0 (spatialProj4 x_end)) ∈ exteriorBall3 S.R_end
    rw [spatialProj4_spacetimePoint4]
    exact hx
  conv_lhs => rw [hx_eq]
  exact pderiv4_stationary_inv_on_end4 S hstat μ (x_end 0) h0_mem

private lemma hasDerivAt_const_div_real {c t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ => c / τ) (-(c / t ^ 2)) t := by
  have hinv : HasDerivAt (fun τ : ℝ => τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have h1 : HasDerivAt (fun τ : ℝ => c * τ⁻¹) (c * -(t ^ 2)⁻¹) t := hinv.const_mul c
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => (div_eq_mul_inv c τ).symm)) |>.congr_deriv ?_
  field_simp [ht]

private lemma hasDerivAt_one_div_sq_real {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ => 1 / τ ^ 2) (-(2 / t ^ 3)) t := by
  have hfn : (fun τ : ℝ => 1 / τ ^ 2) = fun τ : ℝ => (τ * τ)⁻¹ := by
    ext τ; rw [one_div, sq]
  rw [hfn]
  have hmul : HasDerivAt (fun τ : ℝ => τ * τ) (1 * t + t * 1) t :=
    (hasDerivAt_id t).mul (hasDerivAt_id t)
  have hinv := hmul.inv (mul_ne_zero ht ht)
  convert hinv using 1
  field_simp [ht]; ring

private lemma abs_sub_le_of_deriv_le_on_Icc
    {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hbnd : ∀ t ∈ Icc a b, |f' t| ≤ g' t) :
    |f b - f a| ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t)
      (fun t => f' t - g' t) hlt
      (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).sub (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hc₁_le : f' c₁ - g' c₁ ≤ 0 := by
      linarith [(abs_le.mp (hbnd c₁ ⟨le_of_lt hc₁_mem.1, le_of_lt hc₁_mem.2⟩)).2]
    rw [hc₁_eq, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hc₁_le
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t + g t)
      (fun t => f' t + g' t) hlt
      (fun t ht => ((hf t ht).add (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).add (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hc₂_ge : 0 ≤ f' c₂ + g' c₂ := by
      linarith [(abs_le.mp (hbnd c₂ ⟨le_of_lt hc₂_mem.1, le_of_lt hc₂_mem.2⟩)).1]
    rw [hc₂_eq, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc₂_ge
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma sq_sum_fin4_le (f : Fin 4 → ℝ) :
    (∑ ρ : Fin 4, f ρ) ^ 2 ≤ 4 * ∑ ρ : Fin 4, (f ρ) ^ 2 := by
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 0 - f 2), sq_nonneg (f 0 - f 3),
             sq_nonneg (f 1 - f 2), sq_nonneg (f 1 - f 3), sq_nonneg (f 2 - f 3)]

private lemma sq_sum_fin3x4_le (f : Fin 3 → Fin 4 → ℝ) :
    (∑ l : Fin 3, ∑ ρ : Fin 4, f l ρ) ^ 2 ≤ 12 * ∑ l : Fin 3, ∑ ρ : Fin 4, (f l ρ) ^ 2 := by
  have h3 : (∑ l : Fin 3, ∑ ρ : Fin 4, f l ρ) ^ 2 ≤
      3 * ∑ l : Fin 3, (∑ ρ : Fin 4, f l ρ) ^ 2 := by
    let g : Fin 3 → ℝ := fun l => ∑ ρ : Fin 4, f l ρ
    change (∑ l : Fin 3, g l) ^ 2 ≤ 3 * ∑ l : Fin 3, (g l) ^ 2
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 0 - g 2), sq_nonneg (g 1 - g 2)]
  calc (∑ l : Fin 3, ∑ ρ : Fin 4, f l ρ) ^ 2
      ≤ 3 * ∑ l : Fin 3, (∑ ρ : Fin 4, f l ρ) ^ 2 := h3
    _ ≤ 3 * ∑ l : Fin 3, (4 * ∑ ρ : Fin 4, (f l ρ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => sq_sum_fin4_le (f l)) (by norm_num)
    _ = 12 * ∑ l : Fin 3, ∑ ρ : Fin 4, (f l ρ) ^ 2 := by rw [← Finset.mul_sum]; ring

set_option maxHeartbeats 400000 in
/-- Radial Gronwall bound in the outer end chart: on `{‖y‖ ≥ asymptoticKillingRadius S}`,
`|Z_end^ρ| ≤ C_gr r`, `|∂_{k+1} Z_end^ρ| ≤ C_gr`, `|∂_{j+1} ∂_{k+1} Z_end^ρ| ≤ C_gr / r²`,
and `|∂_{k+1} Z_end^0| ≤ C_gr / r²`. -/
lemma endKillingVec4_radial_gronwall
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    ∃ C_gr > (0 : ℝ),
      ∀ x_end : Vec4,
        asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
        let r := euclidNorm3 (spatialProj4 x_end)
        let Z := endKillingVec4 S A
        (∀ ρ : Fin 4, |Z x_end ρ| ≤ C_gr * r) ∧
        (∀ (k : Fin 3) (ρ : Fin 4), |pderiv4 k.succ (fun z => Z z ρ) x_end| ≤ C_gr) ∧
        (∀ (j k : Fin 3) (ρ : Fin 4),
          |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) x_end| ≤ C_gr / r ^ 2) ∧
        (∀ k : Fin 3, |pderiv4 k.succ (fun z => Z z 0) x_end| ≤ C_gr / r ^ 2) := by
  let R₀ : ℝ := asymptoticKillingRadius S
  have hR₀_gt_end : S.R_end < R₀ := asymptoticKillingRadius_gt_R_end S
  have hR₀_ge1 : (1 : ℝ) ≤ R₀ := asymptoticKillingRadius_ge_one S
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  let Z := endKillingVec4 S A
  have hZ_kill := isKillingField4_endKillingVec4 S A
  -- Bound `|Z|` and `|∂Z|` uniformly on the compact initial sphere `Sph₀ = euclidSphere3 0 R₀`.
  let Sph₀ : Set Vec3 := euclidSphere3 0 R₀
  have hSph₀_compact : IsCompact Sph₀ := isCompact_euclidSphere3 0 (le_of_lt hR₀_pos)
  have hSph₀_U : ∀ y₀ ∈ Sph₀, spacetimePoint4 0 y₀ ∈ U := by
    intro y₀ hy₀
    change S.R_end ^ 2 < euclidNormSq3 (spatialProj4 (spacetimePoint4 0 y₀))
    rw [spatialProj4_spacetimePoint4]
    have hsq : euclidNormSq3 y₀ = R₀ ^ 2 := by simpa [Sph₀, euclidSphere3] using hy₀
    rw [hsq]; nlinarith [S.R_end_pos]
  let init_sum : Vec3 → ℝ := fun y₀ =>
    (∑ ρ : Fin 4, |Z (spacetimePoint4 0 y₀) ρ|) +
    (∑ k : Fin 3, ∑ ρ : Fin 4, |pderiv4 k.succ (fun z => Z z ρ) (spacetimePoint4 0 y₀)|)
  have hlift0 : Continuous (fun y₀ : Vec3 => spacetimePoint4 0 y₀) :=
    continuous_pi fun μ => Fin.cases continuous_const (fun i => continuous_apply i) μ
  have hinit_cont : ContinuousOn init_sum Sph₀ := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum Finset.univ fun ρ _ => ?_
      exact (((hZ_kill.smooth ρ).continuousOn.comp hlift0.continuousOn hSph₀_U)).abs
    · refine continuousOn_finsetSum Finset.univ fun k _ =>
        continuousOn_finsetSum Finset.univ fun ρ _ => ?_
      exact ((contDiffOn_pderiv4_top k.succ hU (hZ_kill.smooth ρ)).continuousOn.comp
        hlift0.continuousOn hSph₀_U).abs
  have hy₀_base : (![R₀, 0, 0] : Vec3) ∈ Sph₀ := by
    change euclidNormSq3 (![R₀, 0, 0] - 0) = R₀ ^ 2
    unfold euclidNormSq3; simp [Fin.sum_univ_three]
  obtain ⟨y_m, hy_m_mem, hy_m_max⟩ :=
    hSph₀_compact.exists_isMaxOn ⟨![R₀, 0, 0], hy₀_base⟩ hinit_cont
  obtain ⟨M₀, hM₀_def⟩ : ∃ x : ℝ, x = max 1 (init_sum y_m) := ⟨_, rfl⟩
  have hM₀_pos : 0 < M₀ := hM₀_def ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_exp : ℝ := 44928 * S.C_af
  have hK_pos : 0 < K_exp := by positivity [S.C_af_pos]
  obtain ⟨E_bound, hEb_def⟩ : ∃ x : ℝ, x = (26 * M₀ ^ 2 + 1) * Real.exp (K_exp / R₀) := ⟨_, rfl⟩
  have hE_bound_pos : 0 < E_bound := by rw [hEb_def]; positivity
  obtain ⟨M_E, hME_def⟩ : ∃ x : ℝ, x = Real.sqrt E_bound := ⟨_, rfl⟩
  have hME_pos : 0 < M_E := hME_def ▸ Real.sqrt_pos.mpr hE_bound_pos
  obtain ⟨C_gr, hCgr_def⟩ : ∃ x : ℝ, x = max (4 * M_E) (max (600 * S.C_af * M_E) 1) := ⟨_, rfl⟩
  have hCgr_pos : 0 < C_gr :=
    hCgr_def ▸ lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C_gr, hCgr_pos, fun x_end hr => ?_⟩
  let y : Vec3 := spatialProj4 x_end
  let r : ℝ := euclidNorm3 y
  have hr_ge_R₀ : R₀ ≤ r := hr
  have hr_ge1 : (1 : ℝ) ≤ r := le_trans hR₀_ge1 hr_ge_R₀
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hx_U : x_end ∈ U := by
    change S.R_end ^ 2 < euclidNormSq3 y
    have hsq : r ^ 2 = euclidNormSq3 y := sq_euclidNorm3 y
    nlinarith [S.R_end_pos]
  -- Unit radial direction `u = (1 / r) • y`:
  let u : Vec3 := (1 / r) • y
  have hu_sq : euclidNormSq3 u = 1 := by
    dsimp [u]; rw [euclidNormSq3_smul, ← sq_euclidNorm3 y]
    change (1 / r) ^ 2 * r ^ 2 = 1
    field_simp [ne_of_gt hr_pos]
  have hu_norm : euclidNorm3 u = 1 := by
    unfold euclidNorm3; rw [hu_sq, Real.sqrt_one]
  have hu_coord_le : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
    have hsq : (u k) ^ 2 ≤ 1 := by
      rw [← hu_sq]; unfold euclidNormSq3
      exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ k)
    rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
  have hy_eq : r • u = y := by
    dsimp [u]; rw [smul_smul]; field_simp [ne_of_gt hr_pos]; exact one_smul ℝ y
  have hy₀_sph : R₀ • u ∈ Sph₀ := by
    change euclidNormSq3 (R₀ • u - 0) = R₀ ^ 2
    rw [sub_zero, euclidNormSq3_smul, hu_sq, mul_one]
  -- Along the ray `t ∈ [R₀, ∞)`, define `Z_t`, `D_t`, `Z_t'`, `D_t'`, `A_t`, `E`:
  let p : ℝ → Vec4 := fun t => spacetimePoint4 0 (t • u)
  have hp_norm : ∀ t : ℝ, 0 ≤ t → euclidNorm3 (spatialProj4 (p t)) = t := by
    intro t ht
    rw [spatialProj4_spacetimePoint4]
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hu_sq, mul_one, Real.sqrt_sq ht]
  have hp_ext : ∀ t : ℝ, R₀ ≤ t → t • u ∈ exteriorBall3 S.R_end := by
    intro t ht
    change S.R_end ^ 2 < euclidNormSq3 (t • u)
    rw [euclidNormSq3_smul, hu_sq, mul_one]
    nlinarith [S.R_end_pos]
  let Z_t : ℝ → Fin 4 → ℝ := fun t ρ => Z (p t) ρ
  let D_t : ℝ → Fin 3 → Fin 4 → ℝ := fun t k ρ => pderiv4 k.succ (fun z => Z z ρ) (p t)
  let Z_t' : ℝ → Fin 4 → ℝ := fun t ρ => ∑ k : Fin 3, u k * D_t t k ρ
  let D_t' : ℝ → Fin 3 → Fin 4 → ℝ := fun t k ρ =>
    ∑ j : Fin 3, u j * pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)
  let A_t : ℝ → Fin 4 → ℝ := fun t ρ => Z_t t ρ - t * Z_t' t ρ
  let A_t' : ℝ → Fin 4 → ℝ := fun t ρ => -t * ∑ k : Fin 3, u k * D_t' t k ρ
  let E : ℝ → ℝ := fun t =>
    (1 / t ^ 2) * (∑ ρ : Fin 4, (A_t t ρ) ^ 2) +
    (∑ k : Fin 3, ∑ ρ : Fin 4, (D_t t k ρ) ^ 2) + 1
  let E' : ℝ → ℝ := fun t =>
    -(2 / t ^ 3) * (∑ ρ : Fin 4, (A_t t ρ) ^ 2) +
    (2 / t ^ 2) * (∑ ρ : Fin 4, A_t t ρ * A_t' t ρ) +
    2 * (∑ k : Fin 3, ∑ ρ : Fin 4, D_t t k ρ * D_t' t k ρ)
  have hZt_hd : ∀ t : ℝ, R₀ ≤ t → ∀ ρ : Fin 4, HasDerivAt (fun τ => Z_t τ ρ) (Z_t' t ρ) t := by
    intro t ht ρ
    have hd := hasDerivAt_along_spatial_line4 S (hZ_kill.smooth ρ) 0 u t
      (by simpa only [zero_add] using hp_ext t ht)
    simpa only [Z_t, Z_t', D_t, p, zero_add] using hd
  have hDt_hd : ∀ t : ℝ, R₀ ≤ t → ∀ (k : Fin 3) (ρ : Fin 4),
      HasDerivAt (fun τ => D_t τ k ρ) (D_t' t k ρ) t := by
    intro t ht k ρ
    have hd := hasDerivAt_along_spatial_line4 S
      (contDiffOn_pderiv4_top k.succ hU (hZ_kill.smooth ρ)) 0 u t
      (by simpa only [zero_add] using hp_ext t ht)
    simpa only [D_t, D_t', p, zero_add] using hd
  have hAt_hd : ∀ t : ℝ, R₀ ≤ t → ∀ ρ : Fin 4, HasDerivAt (fun τ => A_t τ ρ) (A_t' t ρ) t := by
    intro t ht ρ
    have hZ'_hd : HasDerivAt (fun τ => Z_t' τ ρ) (∑ k : Fin 3, u k * D_t' t k ρ) t :=
      HasDerivAt.fun_sum fun k _ => (hDt_hd t ht k ρ).const_mul (u k)
    have hmul : HasDerivAt (fun τ => τ * Z_t' τ ρ)
        (1 * Z_t' t ρ + t * ∑ k : Fin 3, u k * D_t' t k ρ) t :=
      (hasDerivAt_id t).mul hZ'_hd
    have hsub : HasDerivAt (fun τ => A_t τ ρ)
        (Z_t' t ρ - (1 * Z_t' t ρ + t * ∑ k : Fin 3, u k * D_t' t k ρ)) t :=
      (hZt_hd t ht ρ).sub hmul
    refine hsub.congr_deriv ?_
    dsimp [A_t']
    ring
  have hE_hd : ∀ t : ℝ, R₀ ≤ t → HasDerivAt E (E' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hinv_sq : HasDerivAt (fun τ : ℝ => 1 / τ ^ 2) (-(2 / t ^ 3)) t :=
      hasDerivAt_one_div_sq_real ht_ne
    have hsumA : HasDerivAt (fun τ => ∑ ρ : Fin 4, (A_t τ ρ) ^ 2)
        (∑ ρ : Fin 4, 2 * A_t t ρ * A_t' t ρ) t := by
      refine HasDerivAt.fun_sum fun ρ _ => ?_
      have h1 := (hAt_hd t ht ρ).pow 2
      convert h1 using 1
      ring
    have hsumD : HasDerivAt (fun τ => ∑ k : Fin 3, ∑ ρ : Fin 4, (D_t τ k ρ) ^ 2)
        (∑ k : Fin 3, ∑ ρ : Fin 4, 2 * D_t t k ρ * D_t' t k ρ) t := by
      refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun ρ _ => ?_
      have h1 := (hDt_hd t ht k ρ).pow 2
      convert h1 using 1
      ring
    have h12 := (hinv_sq.mul hsumA).add hsumD |>.add_const 1
    convert h12 using 1
    dsimp [E']
    simp only [Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun ρ _ => by ring
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ρ _ => by ring
  -- Differential inequality `E'(t) ≤ (K_exp / t ^ 2) * E(t)` for all `t ≥ R₀`:
  have hE'_le : ∀ t : ℝ, R₀ ≤ t → E' t ≤ (K_exp / t ^ 2) * E t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht
    have ht_nn : 0 ≤ t := le_of_lt ht_pos
    have hpt_rad : asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 (p t)) := by
      rw [hp_norm t ht_nn]; exact ht
    let SA : ℝ := ∑ ρ : Fin 4, |A_t t ρ| / t
    let SD : ℝ := ∑ k : Fin 3, ∑ ρ : Fin 4, |D_t t k ρ|
    have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) ht_nn
    have hSD_nn : 0 ≤ SD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hSA_sq : SA ^ 2 ≤ 4 * E t := by
      have h1 := sq_sum_fin4_le (fun ρ => |A_t t ρ| / t)
      have h2 : (∑ ρ : Fin 4, (|A_t t ρ| / t) ^ 2) =
          (1 / t ^ 2) * ∑ ρ : Fin 4, (A_t t ρ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by rw [div_pow, sq_abs]; ring
      rw [h2] at h1
      have hD_nn : 0 ≤ ∑ k : Fin 3, ∑ ρ : Fin 4, (D_t t k ρ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp [E]; linarith
    have hSD_sq : SD ^ 2 ≤ 12 * E t := by
      have h1 := sq_sum_fin3x4_le (fun k ρ => |D_t t k ρ|)
      have h2 : (∑ k : Fin 3, ∑ ρ : Fin 4, |D_t t k ρ| ^ 2) =
          ∑ k : Fin 3, ∑ ρ : Fin 4, (D_t t k ρ) ^ 2 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ρ _ => sq_abs _
      rw [h2] at h1
      have hA_nn : 0 ≤ (1 / t ^ 2) * ∑ ρ : Fin 4, (A_t t ρ) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp [E]; linarith
    -- Bound `(∑ m : Fin 3, |Z_t t m.succ|) / t ≤ SA + SD`:
    have hZt_div_le : (∑ m : Fin 3, |Z_t t m.succ|) / t ≤ SA + SD := by
      have hZ_each : ∀ m : Fin 3, |Z_t t m.succ| ≤ |A_t t m.succ| + t * ∑ k : Fin 3, |D_t t k m.succ| := by
        intro m
        have heq : Z_t t m.succ = A_t t m.succ + t * Z_t' t m.succ := by dsimp [A_t]; ring
        have hZ'_le : |Z_t' t m.succ| ≤ ∑ k : Fin 3, |D_t t k m.succ| := by
          calc |∑ k : Fin 3, u k * D_t t k m.succ|
              ≤ ∑ k : Fin 3, |u k * D_t t k m.succ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin 3, 1 * |D_t t k m.succ| :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_coord_le k) (abs_nonneg _)
            _ = ∑ k : Fin 3, |D_t t k m.succ| := by simp
        rw [heq]
        calc |A_t t m.succ + t * Z_t' t m.succ|
            ≤ |A_t t m.succ| + |t * Z_t' t m.succ| := abs_add_le _ _
          _ = |A_t t m.succ| + t * |Z_t' t m.succ| := by rw [abs_mul, abs_of_pos ht_pos]
          _ ≤ |A_t t m.succ| + t * ∑ k : Fin 3, |D_t t k m.succ| :=
              add_le_add_right (mul_le_mul_of_nonneg_left hZ'_le ht_nn) _
      have hsum3 := Finset.sum_le_sum (s := Finset.univ) fun m _ => hZ_each m
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum3
      have hA3 : (∑ m : Fin 3, |A_t t m.succ|) ≤ t * SA := by
        have hle : (∑ m : Fin 3, |A_t t m.succ|) ≤ ∑ ρ : Fin 4, |A_t t ρ| := by
          rw [Fin.sum_univ_succ (fun ρ : Fin 4 => |A_t t ρ|)]; linarith [abs_nonneg (A_t t 0)]
        have hSA_mul : t * SA = ∑ ρ : Fin 4, |A_t t ρ| := by
          dsimp [SA]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ _ => mul_div_cancel₀ _ (ne_of_gt ht_pos)
        linarith
      have hD3 : (∑ m : Fin 3, ∑ k : Fin 3, |D_t t k m.succ|) ≤ SD := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Fin.sum_univ_succ (fun ρ : Fin 4 => |D_t t k ρ|)]
        linarith [abs_nonneg (D_t t k 0)]
      rw [div_le_iff₀ ht_pos]
      have hD3_mul : t * (∑ m : Fin 3, ∑ k : Fin 3, |D_t t k m.succ|) ≤ t * SD :=
        mul_le_mul_of_nonneg_left hD3 ht_nn
      linarith
    -- Bound `∑ k, ∑ ρ, |D_t' t k ρ| ≤ 216 * S.C_af * ((SA + 2 * SD) / t ^ 2)`:
    have hDt'_sum_le :
        (∑ k : Fin 3, ∑ ρ : Fin 4, |D_t' t k ρ|) ≤
          216 * S.C_af * ((SA + 2 * SD) / t ^ 2) := by
      have hk_each : ∀ k : Fin 3,
          (∑ ρ : Fin 4, |D_t' t k ρ|) ≤ 72 * S.C_af * ((SA + 2 * SD) / t ^ 2) := by
        intro k
        have h1 : (∑ ρ : Fin 4, |D_t' t k ρ|) ≤
            ∑ j : Fin 3, ∑ ρ : Fin 4, |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun ρ _ => ?_
          calc |∑ j : Fin 3, u j * pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)|
              ≤ ∑ j : Fin 3, |u j * pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin 3, 1 * |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)| :=
                Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_coord_le j) (abs_nonneg _)
            _ = _ := by simp
        have hj_each : ∀ j : Fin 3,
            (∑ ρ : Fin 4, |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) (p t)|) ≤
              24 * S.C_af * ((SA + 2 * SD) / t ^ 2) := by
          intro j
          have hb := pderiv2_endKillingVec4_bound S A hpt_rad j k
          dsimp only at hb
          rw [hp_norm t ht_nn] at hb
          have hdiv3 : (∑ m : Fin 3, |Z_t t m.succ|) / t ^ 3 =
              ((∑ m : Fin 3, |Z_t t m.succ|) / t) / t ^ 2 := by ring
          have hle_num :
              (∑ m : Fin 3, |Z_t t m.succ|) / t ^ 3 + SD / t ^ 2 ≤ (SA + 2 * SD) / t ^ 2 := by
            rw [hdiv3, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith [hZt_div_le]) (sq_nonneg t)
          exact le_trans hb (mul_le_mul_of_nonneg_left hle_num (by positivity [S.C_af_pos]))
        have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj_each j
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_j
        norm_num at hsum_j
        linarith
      have hsum_k := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk_each k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_k
      norm_num at hsum_k
      linarith
    -- Bound `∑ ρ, |A_t' t ρ| ≤ t * ∑ k, ∑ ρ, |D_t' t k ρ|`:
    have hAt'_sum_le :
        (∑ ρ : Fin 4, |A_t' t ρ|) ≤ t * ∑ k : Fin 3, ∑ ρ : Fin 4, |D_t' t k ρ| := by
      have h1 : ∀ ρ : Fin 4, |A_t' t ρ| ≤ t * ∑ k : Fin 3, |D_t' t k ρ| := by
        intro ρ
        dsimp [A_t']
        rw [abs_mul, abs_neg, abs_of_pos ht_pos]
        refine mul_le_mul_of_nonneg_left ?_ ht_nn
        calc |∑ k : Fin 3, u k * D_t' t k ρ|
            ≤ ∑ k : Fin 3, |u k * D_t' t k ρ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin 3, 1 * |D_t' t k ρ| :=
              Finset.sum_le_sum fun k _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_coord_le k) (abs_nonneg _)
          _ = ∑ k : Fin 3, |D_t' t k ρ| := by simp
      have hsum_ρ := Finset.sum_le_sum (s := Finset.univ) fun ρ _ => h1 ρ
      rw [← Finset.mul_sum, Finset.sum_comm (f := fun ρ k => |D_t' t k ρ|)] at hsum_ρ
      exact hsum_ρ
    -- Combine into `E'(t)`:
    have htermA :
        (2 / t ^ 2) * (∑ ρ : Fin 4, A_t t ρ * A_t' t ρ) ≤
          (432 * S.C_af / t ^ 2) * (SA * (SA + 2 * SD)) := by
      have h1 : (2 / t ^ 2) * (∑ ρ : Fin 4, A_t t ρ * A_t' t ρ) ≤
          (2 / t) * ∑ ρ : Fin 4, (|A_t t ρ| / t) * |A_t' t ρ| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have habs : A_t t ρ * A_t' t ρ ≤ |A_t t ρ| * |A_t' t ρ| := by
          rw [← abs_mul]; exact le_abs_self _
        have hrew : (2 / t) * ((|A_t t ρ| / t) * |A_t' t ρ|) =
            (2 / t ^ 2) * (|A_t t ρ| * |A_t' t ρ|) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left habs (by positivity)
      have h2 : (∑ ρ : Fin 4, (|A_t t ρ| / t) * |A_t' t ρ|) ≤ SA * ∑ ρ : Fin 4, |A_t' t ρ| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have hsingle : |A_t t ρ| / t ≤ SA :=
          Finset.single_le_sum (f := fun σ : Fin 4 => |A_t t σ| / t)
            (fun _ _ => div_nonneg (abs_nonneg _) ht_nn) (Finset.mem_univ ρ)
        exact mul_le_mul_of_nonneg_right hsingle (abs_nonneg _)
      have h3 : (2 / t) * (SA * ∑ ρ : Fin 4, |A_t' t ρ|) ≤
          (2 / t) * (SA * (t * (216 * S.C_af * ((SA + 2 * SD) / t ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (le_trans hAt'_sum_le (mul_le_mul_of_nonneg_left hDt'_sum_le ht_nn)) hSA_nn)
          (by positivity)
      have hrew3 : (2 / t) * (SA * (t * (216 * S.C_af * ((SA + 2 * SD) / t ^ 2)))) =
          (432 * S.C_af / t ^ 2) * (SA * (SA + 2 * SD)) := by
        field_simp [ne_of_gt ht_pos]; ring
      rw [hrew3] at h3
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h3)
    have htermD :
        2 * (∑ k : Fin 3, ∑ ρ : Fin 4, D_t t k ρ * D_t' t k ρ) ≤
          (432 * S.C_af / t ^ 2) * (SD * (SA + 2 * SD)) := by
      have h1 : (∑ k : Fin 3, ∑ ρ : Fin 4, D_t t k ρ * D_t' t k ρ) ≤
          SD * (∑ k : Fin 3, ∑ ρ : Fin 4, |D_t' t k ρ|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have habs : D_t t k ρ * D_t' t k ρ ≤ |D_t t k ρ| * |D_t' t k ρ| := by
          rw [← abs_mul]; exact le_abs_self _
        have h1_le : |D_t t k ρ| ≤ ∑ σ : Fin 4, |D_t t k σ| :=
          Finset.single_le_sum (f := fun σ : Fin 4 => |D_t t k σ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
        have h2_le : (∑ σ : Fin 4, |D_t t k σ|) ≤ SD :=
          Finset.single_le_sum
            (f := fun l : Fin 3 => ∑ σ : Fin 4, |D_t t l σ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        exact le_trans habs (mul_le_mul_of_nonneg_right (le_trans h1_le h2_le) (abs_nonneg _))
      calc 2 * (∑ k : Fin 3, ∑ ρ : Fin 4, D_t t k ρ * D_t' t k ρ)
          ≤ 2 * (SD * (∑ k : Fin 3, ∑ ρ : Fin 4, |D_t' t k ρ|)) := by linarith
        _ ≤ 2 * (SD * (216 * S.C_af * ((SA + 2 * SD) / t ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDt'_sum_le hSD_nn) (by norm_num)
        _ = (432 * S.C_af / t ^ 2) * (SD * (SA + 2 * SD)) := by ring
    have hneg_first : -(2 / t ^ 3) * (∑ ρ : Fin 4, (A_t t ρ) ^ 2) ≤ 0 := by
      have hnn1 : 0 ≤ 2 / t ^ 3 := by positivity
      have hnn2 : 0 ≤ ∑ ρ : Fin 4, (A_t t ρ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [hnn1, hnn2]
    have hquad_le : (SA + SD) * (SA + 2 * SD) ≤ 104 * E t := by
      have hstep1 : (SA + SD) * (SA + 2 * SD) ≤ (SA + 2 * SD) ^ 2 := by
        nlinarith only [hSA_nn, hSD_nn]
      have hstep2 : (SA + 2 * SD) ^ 2 ≤ 2 * SA ^ 2 + 8 * SD ^ 2 := by
        nlinarith only [sq_nonneg (SA - 2 * SD)]
      linarith only [hstep1, hstep2, hSA_sq, hSD_sq]
    have hcomb :
        (432 * S.C_af / t ^ 2) * (SA * (SA + 2 * SD)) +
        (432 * S.C_af / t ^ 2) * (SD * (SA + 2 * SD)) ≤
          (K_exp / t ^ 2) * E t := by
      have heq1 :
          (432 * S.C_af / t ^ 2) * (SA * (SA + 2 * SD)) +
          (432 * S.C_af / t ^ 2) * (SD * (SA + 2 * SD)) =
            (432 * S.C_af / t ^ 2) * ((SA + SD) * (SA + 2 * SD)) := by ring
      rw [heq1]
      calc (432 * S.C_af / t ^ 2) * ((SA + SD) * (SA + 2 * SD))
          ≤ (432 * S.C_af / t ^ 2) * (104 * E t) :=
            mul_le_mul_of_nonneg_left hquad_le (by positivity [S.C_af_pos])
        _ = (K_exp / t ^ 2) * E t := by dsimp [K_exp]; ring
    exact (add_le_add (add_le_add hneg_first htermA) htermD).trans
      (by simpa only [zero_add] using hcomb)
  -- Monotonicity of `G(t) = E(t) * Real.exp (K_exp / t)` on `[R₀, r]`:
  let G : ℝ → ℝ := fun t => E t * Real.exp (K_exp / t)
  have hG_hd : ∀ t : ℝ, R₀ ≤ t →
      HasDerivAt G ((E' t - (K_exp / t ^ 2) * E t) * Real.exp (K_exp / t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdiv : HasDerivAt (fun τ : ℝ => K_exp / τ) (-(K_exp / t ^ 2)) t :=
      hasDerivAt_const_div_real ht_ne
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (K_exp / τ))
        (Real.exp (K_exp / t) * (-(K_exp / t ^ 2))) t :=
      Real.hasDerivAt_exp (K_exp / t) |>.comp t hdiv
    have hprod := (hE_hd t ht).mul hexp
    convert hprod using 1
    ring
  have hGr_le_GR₀ : G r ≤ G R₀ := by
    rcases eq_or_lt_of_le hr_ge_R₀ with h_eq | h_lt
    · rw [← h_eq]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G _ h_lt
        (fun t ht => (hG_hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => hG_hd t (le_of_lt ht.1))
      have hnonpos : (E' c - (K_exp / c ^ 2) * E c) * Real.exp (K_exp / c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hE'_le c (le_of_lt hc_mem.1)])
          (le_of_lt (Real.exp_pos _))
      rw [hc_eq, div_le_iff₀ (sub_pos.mpr h_lt), zero_mul] at hnonpos
      linarith
  -- Bound `E(R₀) ≤ 26 * M₀ ^ 2 + 1`:
  have hER₀_le : E R₀ ≤ 26 * M₀ ^ 2 + 1 := by
    have hinit_le : init_sum (R₀ • u) ≤ M₀ := by
      rw [hM₀_def]; exact le_trans (hy_m_max hy₀_sph) (le_max_right _ _)
    have hZ0_sum : (∑ ρ : Fin 4, |Z_t R₀ ρ|) ≤ M₀ := by
      have hnn : 0 ≤ ∑ k : Fin 3, ∑ ρ : Fin 4,
          |pderiv4 k.succ (fun z => Z z ρ) (spacetimePoint4 0 (R₀ • u))| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [init_sum] at hinit_le
      dsimp [Z_t, p]
      linarith
    have hD0_sum : (∑ k : Fin 3, ∑ ρ : Fin 4, |D_t R₀ k ρ|) ≤ M₀ := by
      have hnn : 0 ≤ ∑ ρ : Fin 4, |Z (spacetimePoint4 0 (R₀ • u)) ρ| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [init_sum] at hinit_le
      dsimp [D_t, p]
      linarith
    have hD0_sq : (∑ k : Fin 3, ∑ ρ : Fin 4, (D_t R₀ k ρ) ^ 2) ≤ M₀ ^ 2 := by
      have heach : ∀ k ρ, |D_t R₀ k ρ| ≤ M₀ := fun k ρ => by
        have h1 : |D_t R₀ k ρ| ≤ ∑ σ : Fin 4, |D_t R₀ k σ| :=
          Finset.single_le_sum (f := fun σ : Fin 4 => |D_t R₀ k σ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
        have h2 : (∑ σ : Fin 4, |D_t R₀ k σ|) ≤ ∑ l : Fin 3, ∑ σ : Fin 4, |D_t R₀ l σ| :=
          Finset.single_le_sum (f := fun l : Fin 3 => ∑ σ : Fin 4, |D_t R₀ l σ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        exact le_trans h1 (le_trans h2 hD0_sum)
      calc (∑ k : Fin 3, ∑ ρ : Fin 4, (D_t R₀ k ρ) ^ 2)
          = ∑ k : Fin 3, ∑ ρ : Fin 4, |D_t R₀ k ρ| * |D_t R₀ k ρ| :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ρ _ => by rw [← sq_abs, sq]
        _ ≤ ∑ k : Fin 3, ∑ ρ : Fin 4, M₀ * |D_t R₀ k ρ| :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ρ _ =>
              mul_le_mul_of_nonneg_right (heach k ρ) (abs_nonneg _)
        _ = M₀ * ∑ k : Fin 3, ∑ ρ : Fin 4, |D_t R₀ k ρ| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ M₀ * M₀ := mul_le_mul_of_nonneg_left hD0_sum (le_of_lt hM₀_pos)
        _ = M₀ ^ 2 := (sq M₀).symm
    have hA0_div_each : ∀ ρ : Fin 4, |A_t R₀ ρ| / R₀ ≤ 2 * M₀ := by
      intro ρ
      have hZ_le : |Z_t R₀ ρ| ≤ M₀ :=
        le_trans
          (Finset.single_le_sum (f := fun σ : Fin 4 => |Z_t R₀ σ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ))
          hZ0_sum
      have hZ'_le : |Z_t' R₀ ρ| ≤ M₀ := by
        calc |∑ k : Fin 3, u k * D_t R₀ k ρ|
            ≤ ∑ k : Fin 3, |u k * D_t R₀ k ρ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin 3, 1 * |D_t R₀ k ρ| :=
              Finset.sum_le_sum fun k _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_coord_le k) (abs_nonneg _)
          _ = ∑ k : Fin 3, |D_t R₀ k ρ| := by simp
          _ ≤ ∑ k : Fin 3, ∑ σ : Fin 4, |D_t R₀ k σ| :=
              Finset.sum_le_sum fun k _ =>
                Finset.single_le_sum (f := fun σ : Fin 4 => |D_t R₀ k σ|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
          _ ≤ M₀ := hD0_sum
      have habsA : |A_t R₀ ρ| ≤ M₀ + R₀ * M₀ := by
        dsimp [A_t]
        calc |Z_t R₀ ρ - R₀ * Z_t' R₀ ρ|
            ≤ |Z_t R₀ ρ| + |R₀ * Z_t' R₀ ρ| := abs_sub _ _
          _ = |Z_t R₀ ρ| + R₀ * |Z_t' R₀ ρ| := by rw [abs_mul, abs_of_pos hR₀_pos]
          _ ≤ M₀ + R₀ * M₀ := by nlinarith
      rw [div_le_iff₀ hR₀_pos]
      nlinarith
    have hA0_sq : (1 / R₀ ^ 2) * (∑ ρ : Fin 4, (A_t R₀ ρ) ^ 2) ≤ 16 * M₀ ^ 2 := by
      have hrew : (1 / R₀ ^ 2) * (∑ ρ : Fin 4, (A_t R₀ ρ) ^ 2) =
          ∑ ρ : Fin 4, (|A_t R₀ ρ| / R₀) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by rw [div_pow, sq_abs]; ring
      rw [hrew]
      have hsum4 : (∑ ρ : Fin 4, (|A_t R₀ ρ| / R₀) ^ 2) ≤ ∑ _ρ : Fin 4, (2 * M₀) ^ 2 :=
        Finset.sum_le_sum fun ρ _ => by
          have h1 := hA0_div_each ρ
          nlinarith [div_nonneg (abs_nonneg (A_t R₀ ρ)) (le_of_lt hR₀_pos)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum4
      norm_num at hsum4
      linarith
    dsimp [E]
    nlinarith
  have hEr_le : E r ≤ E_bound := by
    have h1 : E r ≤ G r := by
      dsimp [G]
      have hE_nn : 0 ≤ E r := by
        have ha : 0 ≤ (1 / r ^ 2) * ∑ ρ : Fin 4, (A_t r ρ) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hd : 0 ≤ ∑ k : Fin 3, ∑ ρ : Fin 4, (D_t r k ρ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp [E]; linarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (K_exp / r) :=
        Real.one_le_exp (by positivity)
      simpa using mul_le_mul_of_nonneg_left hexp_ge1 hE_nn
    have h2 : G R₀ ≤ E_bound := by
      rw [hEb_def]; dsimp [G]
      exact mul_le_mul_of_nonneg_right hER₀_le (le_of_lt (Real.exp_pos _))
    exact le_trans h1 (le_trans hGr_le_GR₀ h2)
  -- Identify `(p r)` values with `x_end` via time-invariance!
  have hpr_eq : p r = spacetimePoint4 0 y := by dsimp [p]; rw [hy_eq]
  have hZ_x_eq : ∀ ρ : Fin 4, Z x_end ρ = Z_t r ρ := fun ρ => by
    dsimp [Z_t]; rw [hpr_eq]
    exact congr_fun (endKillingVec4_eq_spacetimePoint4_zero S A hx_U) ρ
  have hZ_stat : ∀ ρ : Fin 4, ∀ (s : ℝ), ∀ z ∈ U, Z (stationaryFlow4 s z) ρ = Z z ρ :=
    fun ρ s z hz => congr_fun (endKillingVec4_stationaryFlow4 S A s hz) ρ
  have hpZ_x_eq : ∀ (k : Fin 3) (ρ : Fin 4),
      pderiv4 k.succ (fun z => Z z ρ) x_end = D_t r k ρ := fun k ρ => by
    dsimp [D_t]; rw [hpr_eq]
    exact pderiv4_eq_spacetimePoint4_zero_of_stationary_inv4 S (hZ_stat ρ) k.succ hx_U
  -- Extract component bounds from `E r ≤ E_bound = M_E ^ 2`:
  have hDt_r_le : ∀ (k : Fin 3) (ρ : Fin 4), |D_t r k ρ| ≤ M_E := by
    intro k ρ
    have hsq : (D_t r k ρ) ^ 2 ≤ E_bound := by
      have h1 : (D_t r k ρ) ^ 2 ≤ ∑ σ : Fin 4, (D_t r k σ) ^ 2 :=
        Finset.single_le_sum (f := fun σ : Fin 4 => (D_t r k σ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ρ)
      have h2 : (∑ σ : Fin 4, (D_t r k σ) ^ 2) ≤ ∑ l : Fin 3, ∑ σ : Fin 4, (D_t r l σ) ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin 3 => ∑ σ : Fin 4, (D_t r l σ) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hA_nn : 0 ≤ (1 / r ^ 2) * ∑ σ : Fin 4, (A_t r σ) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h3 : (∑ l : Fin 3, ∑ σ : Fin 4, (D_t r l σ) ^ 2) ≤ E r := by
        dsimp [E]; linarith
      exact le_trans h1 (le_trans h2 (le_trans h3 hEr_le))
    rw [hME_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hAt_r_le : ∀ ρ : Fin 4, |A_t r ρ| ≤ M_E * r := by
    intro ρ
    have hsq : (|A_t r ρ| / r) ^ 2 ≤ E_bound := by
      have hrew : (|A_t r ρ| / r) ^ 2 = (1 / r ^ 2) * (A_t r ρ) ^ 2 := by
        rw [div_pow, sq_abs]; ring
      rw [hrew]
      have h1 : (A_t r ρ) ^ 2 ≤ ∑ σ : Fin 4, (A_t r σ) ^ 2 :=
        Finset.single_le_sum (f := fun σ : Fin 4 => (A_t r σ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ρ)
      have h2 : (1 / r ^ 2) * (A_t r ρ) ^ 2 ≤ (1 / r ^ 2) * ∑ σ : Fin 4, (A_t r σ) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hD_nn : 0 ≤ ∑ l : Fin 3, ∑ σ : Fin 4, (D_t r l σ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 : (1 / r ^ 2) * (∑ σ : Fin 4, (A_t r σ) ^ 2) ≤ E r := by
        dsimp [E]; linarith
      exact le_trans h2 (le_trans h3 hEr_le)
    have hdiv : |A_t r ρ| / r ≤ M_E := by
      have hnn : 0 ≤ |A_t r ρ| / r := div_nonneg (abs_nonneg _) (le_of_lt hr_pos)
      rw [hME_def, ← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq
    rwa [div_le_iff₀ hr_pos] at hdiv
  have hZt_r_le : ∀ ρ : Fin 4, |Z_t r ρ| ≤ 4 * M_E * r := by
    intro ρ
    have heq : Z_t r ρ = A_t r ρ + r * Z_t' r ρ := by dsimp [A_t]; ring
    have hZ'_le : |Z_t' r ρ| ≤ 3 * M_E := by
      calc |∑ k : Fin 3, u k * D_t r k ρ|
          ≤ ∑ k : Fin 3, |u k * D_t r k ρ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 3, 1 * M_E :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]; exact mul_le_mul (hu_coord_le k) (hDt_r_le k ρ) (abs_nonneg _) zero_le_one
        _ = 3 * M_E := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [heq]
    calc |A_t r ρ + r * Z_t' r ρ|
        ≤ |A_t r ρ| + |r * Z_t' r ρ| := abs_add_le _ _
      _ = |A_t r ρ| + r * |Z_t' r ρ| := by rw [abs_mul, abs_of_pos hr_pos]
      _ ≤ M_E * r + r * (3 * M_E) :=
          add_le_add (hAt_r_le ρ) (mul_le_mul_of_nonneg_left hZ'_le (le_of_lt hr_pos))
      _ = 4 * M_E * r := by ring
  have hME_nn : 0 ≤ M_E := by rw [hME_def]; exact Real.sqrt_nonneg _
  have hCaf_nn : 0 ≤ S.C_af := le_of_lt S.C_af_pos
  have hSZ : (∑ m : Fin 3, |Z x_end m.succ|) ≤ 12 * M_E * r := by
    have h1 : (∑ m : Fin 3, |Z x_end m.succ|) ≤ ∑ _m : Fin 3, (4 * M_E * r) :=
      Finset.sum_le_sum fun m _ => by rw [hZ_x_eq m.succ]; exact hZt_r_le m.succ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
    linarith only [h1]
  have hSZ_div : (∑ m : Fin 3, |Z x_end m.succ|) / r ^ 3 ≤ 12 * M_E / r ^ 2 := by
    have hrew : 12 * M_E / r ^ 2 = (12 * M_E * r) / r ^ 3 := by
      field_simp [ne_of_gt hr_pos]
    rw [hrew]
    exact div_le_div_of_nonneg_right hSZ (by positivity)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ
    change |Z x_end ρ| ≤ C_gr * r
    rw [hZ_x_eq ρ]
    have hc1 : 4 * M_E ≤ C_gr := by rw [hCgr_def]; exact le_max_left _ _
    exact le_trans (hZt_r_le ρ) (mul_le_mul_of_nonneg_right hc1 (le_of_lt hr_pos))
  · intro k ρ
    change |pderiv4 k.succ (fun z => Z z ρ) x_end| ≤ C_gr
    rw [hpZ_x_eq k ρ]
    have hc1 : M_E ≤ C_gr := by
      rw [hCgr_def]; exact le_trans (by linarith only [hME_nn] : M_E ≤ 4 * M_E) (le_max_left _ _)
    exact le_trans (hDt_r_le k ρ) hc1
  · intro j k ρ
    change |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) x_end| ≤ C_gr / r ^ 2
    have hb_sum := pderiv2_endKillingVec4_bound S A hr j k
    dsimp only at hb_sum
    have hsingle : |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z ρ)) x_end| ≤
        ∑ σ : Fin 4, |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z σ)) x_end| :=
      Finset.single_le_sum
        (f := fun σ : Fin 4 => |pderiv4 j.succ (pderiv4 k.succ (fun z => Z z σ)) x_end|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
    have hSDZ : (∑ l : Fin 3, ∑ σ : Fin 4, |pderiv4 l.succ (fun z => Z z σ) x_end|) ≤
        12 * M_E := by
      have h1 : (∑ l : Fin 3, ∑ σ : Fin 4, |pderiv4 l.succ (fun z => Z z σ) x_end|) ≤
          ∑ _l : Fin 3, ∑ _σ : Fin 4, M_E :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun σ _ => by
          rw [hpZ_x_eq l σ]; exact hDt_r_le l σ
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat] at h1
      linarith only [h1]
    have hSDZ_div :
        (∑ l : Fin 3, ∑ σ : Fin 4, |pderiv4 l.succ (fun z => Z z σ) x_end|) / r ^ 2 ≤
          12 * M_E / r ^ 2 :=
      div_le_div_of_nonneg_right hSDZ (by positivity)
    have h576 : 24 * S.C_af * (12 * M_E / r ^ 2 + 12 * M_E / r ^ 2) ≤ C_gr / r ^ 2 := by
      have h1 : 24 * S.C_af * (12 * M_E / r ^ 2 + 12 * M_E / r ^ 2) =
          (576 * S.C_af * M_E) / r ^ 2 := by ring
      rw [h1]
      have hle_C : 576 * S.C_af * M_E ≤ C_gr := by
        rw [hCgr_def]
        have hmul : 576 * S.C_af * M_E ≤ 600 * S.C_af * M_E := by
          nlinarith only [hCaf_nn, hME_nn]
        exact le_trans hmul (le_trans (le_max_left _ 1) (le_max_right _ _))
      exact div_le_div_of_nonneg_right hle_C (by positivity)
    exact le_trans hsingle
      (le_trans hb_sum
        (le_trans (mul_le_mul_of_nonneg_left (add_le_add hSZ_div hSDZ_div)
          (by positivity [S.C_af_pos])) h576))
  · intro k
    change |pderiv4 k.succ (fun z => Z z 0) x_end| ≤ C_gr / r ^ 2
    have hb0 := pderiv1_endKillingVec4_zero_bound S A hr k
    dsimp only at hb0
    have hSDk : (∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) ≤ 3 * M_E := by
      have h1 : (∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) ≤
          ∑ _i : Fin 3, M_E :=
        Finset.sum_le_sum fun i _ => by rw [hpZ_x_eq k i.succ]; exact hDt_r_le k i.succ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
      linarith only [h1]
    have hSDk_div :
        (∑ i : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end|) / r ^ 2 ≤
          3 * M_E / r ^ 2 :=
      div_le_div_of_nonneg_right hSDk (by positivity)
    have h30 : 2 * S.C_af * (12 * M_E / r ^ 2 + 3 * M_E / r ^ 2) ≤ C_gr / r ^ 2 := by
      have h1 : 2 * S.C_af * (12 * M_E / r ^ 2 + 3 * M_E / r ^ 2) =
          (30 * S.C_af * M_E) / r ^ 2 := by ring
      rw [h1]
      have hle_C : 30 * S.C_af * M_E ≤ C_gr := by
        rw [hCgr_def]
        have hmul : 30 * S.C_af * M_E ≤ 600 * S.C_af * M_E := by
          nlinarith only [hCaf_nn, hME_nn]
        exact le_trans hmul (le_trans (le_max_left _ 1) (le_max_right _ _))
      exact div_le_div_of_nonneg_right hle_C (by positivity)
    exact le_trans hb0
      (le_trans (mul_le_mul_of_nonneg_left (add_le_add hSZ_div hSDk_div)
        (by positivity [S.C_af_pos])) h30)

/-- Any stationary-invariant smooth function `F` on `stationaryCylinder4 (exteriorBall3 S.R_end)`
whose spatial partial derivatives satisfy `|∂_{k+1} F(x)| ≤ C / ‖spatialProj4 x‖²` for
`‖spatialProj4 x‖ ≥ asymptoticKillingRadius S` approaches a single direction-independent real limit
`c_lim` at `O(‖spatialProj4 x‖⁻¹)`. -/
lemma exists_constant_limit_of_pderiv_inv_sq4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {F : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (stationaryCylinder4 (exteriorBall3 S.R_end)))
    (hF_stat : ∀ x ∈ stationaryCylinder4 (exteriorBall3 S.R_end),
      F x = F (spacetimePoint4 0 (spatialProj4 x)))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hF_deriv : ∀ x : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x) →
      ∀ k : Fin 3, |pderiv4 k.succ F x| ≤ C / (euclidNorm3 (spatialProj4 x)) ^ 2) :
    ∃ c_lim : ℝ,
      ∀ x : Vec4,
        asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x) →
        |F x - c_lim| ≤ 3 * C / euclidNorm3 (spatialProj4 x) := by
  let R₀ : ℝ := asymptoticKillingRadius S
  have hR₀_gt_end : S.R_end < R₀ := asymptoticKillingRadius_gt_R_end S
  have hR₀_ge1 : (1 : ℝ) ≤ R₀ := asymptoticKillingRadius_ge_one S
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  -- Step 1: Along any unit ray `u` (`euclidNormSq3 u = 1`), `|F(0, t₂ • u) - F(0, t₁ • u)| ≤ 3 C (1/t₁ - 1/t₂)` for `R₀ ≤ t₁ ≤ t₂`.
  have hray_diff : ∀ (u : Vec3), euclidNormSq3 u = 1 →
      ∀ t₁ t₂ : ℝ, R₀ ≤ t₁ → t₁ ≤ t₂ →
        |F (spacetimePoint4 0 (t₂ • u)) - F (spacetimePoint4 0 (t₁ • u))| ≤
          3 * C * (1 / t₁ - 1 / t₂) := by
    intro u hu t₁ t₂ ht₁ h12
    have hu_le : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
      have hsq : (u k) ^ 2 ≤ 1 := by
        rw [← hu]; unfold euclidNormSq3
        exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ k)
      rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · let φ_ray : ℝ → ℝ := fun t => F (spacetimePoint4 0 (t • u))
      have hφ_hd : ∀ t : ℝ, R₀ ≤ t →
          HasDerivAt φ_ray
            (∑ k : Fin 3, u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u))) t ∧
          |∑ k : Fin 3, u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u))| ≤ 3 * C / t ^ 2 := by
        intro t ht
        have ht_nn : 0 ≤ t := le_trans (le_of_lt hR₀_pos) ht
        have hext : t • u ∈ exteriorBall3 S.R_end := by
          change S.R_end ^ 2 < euclidNormSq3 (t • u)
          rw [euclidNormSq3_smul, hu, mul_one]; nlinarith [S.R_end_pos]
        have hd := hasDerivAt_along_spatial_line4 S hF_cd 0 u t
          (by simpa only [zero_add] using hext)
        have hnorm_t : euclidNorm3 (spatialProj4 (spacetimePoint4 0 (t • u))) = t := by
          rw [spatialProj4_spacetimePoint4]; unfold euclidNorm3
          rw [euclidNormSq3_smul, hu, mul_one, Real.sqrt_sq ht_nn]
        have hrad : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 (t • u))) := by
          rw [hnorm_t]; exact ht
        have hb : |∑ k : Fin 3, u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u))| ≤
            3 * C / t ^ 2 := by
          calc |∑ k : Fin 3, u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u))|
              ≤ ∑ k : Fin 3, |u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin 3, (1 * (C / t ^ 2)) :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]
                  have hk := hF_deriv _ hrad k
                  rw [hnorm_t] at hk
                  exact mul_le_mul (hu_le k) hk (abs_nonneg _) zero_le_one
            _ = 3 * C / t ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        exact ⟨by simpa only [φ_ray, zero_add] using hd, hb⟩
      have habs := abs_sub_le_of_deriv_le_on_Icc h12
        (f := φ_ray)
        (f' := fun t => ∑ k : Fin 3, u k * pderiv4 k.succ F (spacetimePoint4 0 (t • u)))
        (g := fun t => -(3 * C / t))
        (g' := fun t => 3 * C / t ^ 2)
        (fun t ht => (hφ_hd t (le_trans ht₁ ht.1)).1)
        (fun t ht => by
          have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hR₀_pos (le_trans ht₁ ht.1))
          have h1 := (hasDerivAt_const_div_real (c := 3 * C) ht_ne).neg
          exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
            (neg_neg _))
        (fun t ht => (hφ_hd t (le_trans ht₁ ht.1)).2)
      have hrhs : -(3 * C / t₂) - -(3 * C / t₁) = 3 * C * (1 / t₁ - 1 / t₂) := by ring
      rwa [hrhs] at habs
  -- Step 2: Acute/right-angle chord bound between unit vectors `a, b` with `∑ i, a i * b i ≥ 0`:
  have hchord_diff : ∀ (a b : Vec3),
      euclidNormSq3 a = 1 → euclidNormSq3 b = 1 → 0 ≤ ∑ i : Fin 3, a i * b i →
      ∀ t : ℝ, 2 * R₀ ≤ t →
        |F (spacetimePoint4 0 (t • b)) - F (spacetimePoint4 0 (t • a))| ≤ 24 * C / t := by
    intro a b ha hb hab t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have ha_le : ∀ k : Fin 3, |a k| ≤ 1 := fun k => by
      have hsq : (a k) ^ 2 ≤ 1 := by
        rw [← ha]; unfold euclidNormSq3
        exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ k)
      rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
    have hb_le : ∀ k : Fin 3, |b k| ≤ 1 := fun k => by
      have hsq : (b k) ^ 2 ≤ 1 := by
        rw [← hb]; unfold euclidNormSq3
        exact Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ k)
      rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
    let y₀ : Vec3 := t • a
    let v : Vec3 := t • (b - a)
    let ψ_ch : ℝ → ℝ := fun s => F (spacetimePoint4 0 (y₀ + s • v))
    have hnorm_ge : ∀ s ∈ Icc (0 : ℝ) 1, t / 2 ≤ euclidNorm3 (y₀ + s • v) := by
      intro s hs
      have hcomb : y₀ + s • v = ((1 - s) * t) • a + (s * t) • b := by
        ext i; change t * a i + s * (t * (b i - a i)) = ((1 - s) * t) * a i + (s * t) * b i; ring
      have hsq_exp : euclidNormSq3 (((1 - s) * t) • a + (s * t) • b) =
          ((1 - s) * t) ^ 2 * euclidNormSq3 a + (s * t) ^ 2 * euclidNormSq3 b +
          2 * ((1 - s) * t) * (s * t) * (∑ i : Fin 3, a i * b i) := by
        unfold euclidNormSq3
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hsq_ge : (t / 2) ^ 2 ≤ euclidNormSq3 (y₀ + s • v) := by
        rw [hcomb, hsq_exp, ha, hb]
        have hs_nn : 0 ≤ 2 * ((1 - s) * t) * (s * t) * (∑ i : Fin 3, a i * b i) :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (by linarith [hs.2]) (le_of_lt ht_pos)))
            (mul_nonneg hs.1 (le_of_lt ht_pos))) hab
        have hpoly : (t / 2) ^ 2 ≤ ((1 - s) * t) ^ 2 * 1 + (s * t) ^ 2 * 1 := by
          nlinarith [sq_nonneg ((2 * s - 1) * t)]
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t / 2)]
      exact Real.sqrt_le_sqrt hsq_ge
    have hψ_hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ_ch (∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))) s ∧
        |∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))| ≤ 24 * C / t := by
      intro s hs
      have hge_t2 := hnorm_ge s hs
      have hge_R₀ : R₀ ≤ euclidNorm3 (y₀ + s • v) := le_trans (by linarith) hge_t2
      have hext : y₀ + s • v ∈ exteriorBall3 S.R_end := by
        change S.R_end ^ 2 < euclidNormSq3 (y₀ + s • v)
        rw [← sq_euclidNorm3]
        nlinarith [S.R_end_pos]
      have hd := hasDerivAt_along_spatial_line4 S hF_cd y₀ v s hext
      have hrad : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 (y₀ + s • v))) := by
        rwa [spatialProj4_spacetimePoint4]
      have hvk_le : ∀ k : Fin 3, |v k| ≤ 2 * t := fun k => by
        dsimp [v]
        rw [abs_mul, abs_of_pos ht_pos]
        have h1 : |b k - a k| ≤ |b k| + |a k| := abs_sub _ _
        have h2 : |b k| + |a k| ≤ 2 := by linarith [ha_le k, hb_le k]
        nlinarith
      have hp_le : ∀ k : Fin 3,
          |pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))| ≤ 4 * C / t ^ 2 := by
        intro k
        have hk := hF_deriv _ hrad k
        rw [spatialProj4_spacetimePoint4] at hk
        have hsq_ge : (t / 2) ^ 2 ≤ (euclidNorm3 (y₀ + s • v)) ^ 2 := by
          nlinarith [euclidNorm3_nonneg (y₀ + s • v)]
        have hdiv : C / (euclidNorm3 (y₀ + s • v)) ^ 2 ≤ C / (t / 2) ^ 2 :=
          div_le_div_of_nonneg_left hC_nn (by positivity) hsq_ge
        have hrew : C / (t / 2) ^ 2 = 4 * C / t ^ 2 := by ring
        rw [← hrew]
        exact le_trans hk hdiv
      have hb_sum :
          |∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))| ≤ 24 * C / t := by
        calc |∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))|
            ≤ ∑ k : Fin 3, |v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin 3, ((2 * t) * (4 * C / t ^ 2)) :=
              Finset.sum_le_sum fun k _ => by
                rw [abs_mul]
                exact mul_le_mul (hvk_le k) (hp_le k) (abs_nonneg _) (by positivity)
          _ = 24 * C / t := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
              field_simp [ne_of_gt ht_pos]; ring
      exact ⟨hd, hb_sum⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ_ch
      (fun s => ∑ k : Fin 3, v k * pderiv4 k.succ F (spacetimePoint4 0 (y₀ + s • v)))
      zero_lt_one
      (fun s hs => (hψ_hd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hψ_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).1)
    have h0 : ψ_ch 0 = F (spacetimePoint4 0 (t • a)) := by
      change F (spacetimePoint4 0 (t • a + (0 : ℝ) • v)) = F (spacetimePoint4 0 (t • a))
      rw [zero_smul, add_zero]
    have h1 : ψ_ch 1 = F (spacetimePoint4 0 (t • b)) := by
      dsimp [ψ_ch, y₀, v]
      congr 2; ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h0, sub_zero, div_one] at hc_eq
    rw [← hc_eq]
    exact (hψ_hd c ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩).2
  -- Step 3: Base limit `c_lim` along `e₁ = ![1, 0, 0]`:
  let e₁ : Vec3 := ![1, 0, 0]
  have he₁_sq : euclidNormSq3 e₁ = 1 := by unfold euclidNormSq3; simp [e₁, Fin.sum_univ_three]
  let seq₁ : ℕ → ℝ := fun n => F (spacetimePoint4 0 ((2 * R₀ + (n : ℝ)) • e₁))
  have hseq₁_cauchy : CauchySeq seq₁ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * C / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hm_rad : R₀ ≤ 2 * R₀ + (m : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hn_rad : R₀ ≤ 2 * R₀ + (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have hN_pos : 0 < 2 * R₀ + (N : ℝ) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
    have h3C_lt : 3 * C / (2 * R₀ + (N : ℝ)) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : 3 * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith [hR₀_pos]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      have hle_mn : 2 * R₀ + (m : ℝ) ≤ 2 * R₀ + (n : ℝ) := by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
      have hd := hray_diff e₁ he₁_sq _ _ hm_rad hle_mn
      have hpos_n : 0 < 2 * R₀ + (n : ℝ) := by linarith
      have hsub_le : 3 * C * (1 / (2 * R₀ + (m : ℝ)) - 1 / (2 * R₀ + (n : ℝ))) ≤
          3 * C / (2 * R₀ + (N : ℝ)) := by
        have h1 : 3 * C * (1 / (2 * R₀ + (m : ℝ)) - 1 / (2 * R₀ + (n : ℝ))) ≤
            3 * C / (2 * R₀ + (m : ℝ)) := by
          have hnn : 0 ≤ 3 * C / (2 * R₀ + (n : ℝ)) := by positivity
          have hmul : 3 * C * (1 / (2 * R₀ + (m : ℝ)) - 1 / (2 * R₀ + (n : ℝ))) =
              3 * C / (2 * R₀ + (m : ℝ)) - 3 * C / (2 * R₀ + (n : ℝ)) := by ring
          linarith
        have hmN : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith))
      exact lt_of_le_of_lt (le_trans hd hsub_le) h3C_lt
    · have hle_nm : 2 * R₀ + (n : ℝ) ≤ 2 * R₀ + (m : ℝ) := by
        have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm; linarith
      have hd := hray_diff e₁ he₁_sq _ _ hn_rad hle_nm
      have hpos_m : 0 < 2 * R₀ + (m : ℝ) := by linarith
      have hsub_le : 3 * C * (1 / (2 * R₀ + (n : ℝ)) - 1 / (2 * R₀ + (m : ℝ))) ≤
          3 * C / (2 * R₀ + (N : ℝ)) := by
        have h1 : 3 * C * (1 / (2 * R₀ + (n : ℝ)) - 1 / (2 * R₀ + (m : ℝ))) ≤
            3 * C / (2 * R₀ + (n : ℝ)) := by
          have hnn : 0 ≤ 3 * C / (2 * R₀ + (m : ℝ)) := by positivity
          have hmul : 3 * C * (1 / (2 * R₀ + (n : ℝ)) - 1 / (2 * R₀ + (m : ℝ))) =
              3 * C / (2 * R₀ + (n : ℝ)) - 3 * C / (2 * R₀ + (m : ℝ)) := by ring
          linarith
        have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith))
      exact lt_of_le_of_lt (le_trans hd hsub_le) h3C_lt
  obtain ⟨c_lim, hc_lim_tend⟩ := cauchySeq_tendsto_of_complete hseq₁_cauchy
  refine ⟨c_lim, fun x hr => ?_⟩
  let y : Vec3 := spatialProj4 x
  let r : ℝ := euclidNorm3 y
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
  have hx_U : x ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end ^ 2 < euclidNormSq3 y
    have hsq : r ^ 2 = euclidNormSq3 y := sq_euclidNorm3 y
    nlinarith [S.R_end_pos]
  let u : Vec3 := (1 / r) • y
  have hu_sq : euclidNormSq3 u = 1 := by
    dsimp [u]; rw [euclidNormSq3_smul, ← sq_euclidNorm3 y]
    change (1 / r) ^ 2 * r ^ 2 = 1; field_simp [ne_of_gt hr_pos]
  have hy_eq : r • u = y := by
    dsimp [u]; rw [smul_smul]; field_simp [ne_of_gt hr_pos]; exact one_smul ℝ y
  -- Perpendicular unit vector `w` to `e₁ = ![1, 0, 0]` with `∑ i, w i * u i ≥ 0`:
  let w : Vec3 := if 0 ≤ u 1 then ![0, 1, 0] else ![0, -1, 0]
  have hw_sq : euclidNormSq3 w = 1 := by
    dsimp [w]; split_ifs <;> (unfold euclidNormSq3; simp [Fin.sum_univ_three])
  have he₁_w : 0 ≤ ∑ i : Fin 3, e₁ i * w i := by
    dsimp [e₁, w]; split_ifs <;> simp [Fin.sum_univ_three]
  have hw_u : 0 ≤ ∑ i : Fin 3, w i * u i := by
    dsimp [w]; split_ifs with h1
    · simp [Fin.sum_univ_three]; exact h1
    · simp [Fin.sum_univ_three]; linarith
  -- Compare `F(0, r • u)` with `seq₁ n` at `t_n = 2 * R₀ + n ≥ max (2 * R₀) r` and send `n → ∞`:
  have hFx_eq : F x = F (spacetimePoint4 0 (r • u)) := by
    rw [hy_eq]; exact hF_stat x hx_U
  rw [hFx_eq]
  have hle_of_tend :
      ∀ n : ℕ, r ≤ 2 * R₀ + (n : ℝ) →
        |F (spacetimePoint4 0 (r • u)) - seq₁ n| ≤
          3 * C / r + 51 * C / (2 * R₀ + (n : ℝ)) := by
    intro n hn_ge
    let t_n : ℝ := 2 * R₀ + (n : ℝ)
    have htn_ge2 : 2 * R₀ ≤ t_n := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; dsimp [t_n]; linarith
    have htn_pos : 0 < t_n := lt_of_lt_of_le (by positivity) htn_ge2
    have h1 := hray_diff u hu_sq r t_n hr hn_ge
    have h2 := hchord_diff w u hw_sq hu_sq hw_u t_n htn_ge2
    have h3 := hchord_diff e₁ w he₁_sq hw_sq he₁_w t_n htn_ge2
    rw [abs_sub_comm] at h1
    have htri1 := abs_sub_le
      (F (spacetimePoint4 0 (r • u)))
      (F (spacetimePoint4 0 (t_n • u)))
      (seq₁ n)
    have htri2 := abs_sub_le
      (F (spacetimePoint4 0 (t_n • u)))
      (F (spacetimePoint4 0 (t_n • w)))
      (seq₁ n)
    have h1_rew : 3 * C * (1 / r - 1 / t_n) ≤ 3 * C / r + 3 * C / t_n := by
      have hnn : 0 ≤ 3 * C / t_n := by positivity
      have hmul : 3 * C * (1 / r - 1 / t_n) = 3 * C / r - 3 * C / t_n := by ring
      linarith
    dsimp [seq₁, t_n] at *
    have hsum51 : 3 * C / (2 * R₀ + (n : ℝ)) + 24 * C / (2 * R₀ + (n : ℝ)) +
        24 * C / (2 * R₀ + (n : ℝ)) = 51 * C / (2 * R₀ + (n : ℝ)) := by ring
    linarith
  -- Pass to the limit `n → ∞`:
  have hlhs_tend : Tendsto (fun n : ℕ => |F (spacetimePoint4 0 (r • u)) - seq₁ n|)
      atTop (nhds |F (spacetimePoint4 0 (r • u)) - c_lim|) :=
    ((tendsto_const_nhds.sub hc_lim_tend).abs)
  have hrhs_tend : Tendsto (fun n : ℕ => 3 * C / r + 51 * C / (2 * R₀ + (n : ℝ)))
      atTop (nhds (3 * C / r)) := by
    have h0 : Tendsto (fun n : ℕ => (51 * C) / (2 * R₀ + (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop (2 * R₀) tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := 3 * C / r)).add h0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt r
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hr_le : r ≤ 2 * R₀ + (n : ℝ) := by
    have hNn : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact hle_of_tend n hr_le

/-- Complete asymptotic `𝔰𝔬(3)` structure of `Z_end = endKillingVec4 S A`: there exist a unique
constant skew-symmetric matrix `Ω_∞ : Matrix (Fin 3) (Fin 3) ℝ` (`Ω_∞ᵀ = -Ω_∞`) and `C_lim > 0`
such that on `{‖y‖ ≥ asymptoticKillingRadius S}`,
`|∂_{k+1} Z_end^{i+1}(x) - Ω_{∞, ik}| ≤ C_lim / r`,
`|Z_end^{i+1}(x) - (Ω_∞ *ᵥ y)_i| ≤ C_lim * (1 + Real.log r)`,
`|∂_{k+1} Z_end^0(x)| ≤ C_lim / r²`, and `|Z_end^0(x)| ≤ C_lim / r`. -/
lemma endKillingVec4_asymptotic_so3_limit
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    ∃ (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (C_lim : ℝ),
      0 < C_lim ∧
      Ω_inf.transpose = -Ω_inf ∧
      ∀ x_end : Vec4,
        asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
        let y := spatialProj4 x_end
        let r := euclidNorm3 y
        let Z := endKillingVec4 S A
        (∀ i k : Fin 3, |pderiv4 k.succ (fun z => Z z i.succ) x_end - Ω_inf i k| ≤ C_lim / r) ∧
        (∀ i : Fin 3, |Z x_end i.succ - (Ω_inf.mulVec y) i| ≤ C_lim * (1 + Real.log r)) ∧
        (∀ k : Fin 3, |pderiv4 k.succ (fun z => Z z 0) x_end| ≤ C_lim / r ^ 2) ∧
        (|Z x_end 0| ≤ C_lim / r) := by
  let R₀ : ℝ := asymptoticKillingRadius S
  have hR₀_gt_end : S.R_end < R₀ := asymptoticKillingRadius_gt_R_end S
  have hR₀_ge1 : (1 : ℝ) ≤ R₀ := asymptoticKillingRadius_ge_one S
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  let U := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU : IsOpen U := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  let Z := endKillingVec4 S A
  have hZ_kill := isKillingField4_endKillingVec4 S A
  obtain ⟨C_gr, hCgr_pos, hgr⟩ := endKillingVec4_radial_gronwall S A
  have hZ_stat : ∀ ρ : Fin 4, ∀ (s : ℝ), ∀ z ∈ U, Z (stationaryFlow4 s z) ρ = Z z ρ :=
    fun ρ s z hz => congr_fun (endKillingVec4_stationaryFlow4 S A s hz) ρ
  -- 1. Construct `Ω_inf i k` for each `(i, k) : Fin 3 × Fin 3`:
  have hΩ_exists : ∀ (i k : Fin 3),
      ∃ ω_ik : ℝ, ∀ x_end : Vec4,
        R₀ ≤ euclidNorm3 (spatialProj4 x_end) →
        |pderiv4 k.succ (fun z => Z z i.succ) x_end - ω_ik| ≤
          3 * C_gr / euclidNorm3 (spatialProj4 x_end) := by
    intro i k
    refine exists_constant_limit_of_pderiv_inv_sq4 S
      (contDiffOn_pderiv4_top k.succ hU (hZ_kill.smooth i.succ))
      (fun x hx => pderiv4_eq_spacetimePoint4_zero_of_stationary_inv4 S (hZ_stat i.succ) k.succ hx)
      (le_of_lt hCgr_pos)
      (fun x hr j => (hgr x hr).2.2.1 j k i.succ)
  let Ω_inf : Matrix (Fin 3) (Fin 3) ℝ := fun i k => Exists.choose (hΩ_exists i k)
  have hΩ_bound : ∀ (i k : Fin 3) (x_end : Vec4),
      R₀ ≤ euclidNorm3 (spatialProj4 x_end) →
      |pderiv4 k.succ (fun z => Z z i.succ) x_end - Ω_inf i k| ≤
        3 * C_gr / euclidNorm3 (spatialProj4 x_end) :=
    fun i k => Exists.choose_spec (hΩ_exists i k)
  -- 2. Prove `Ω_inf.transpose = -Ω_inf` from `pderiv1_endKillingVec4_symm_bound`:
  have hΩ_skew : Ω_inf.transpose = -Ω_inf := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    -- Show `|Ω_inf k i + Ω_inf i k| = 0` by evaluating along `![t, 0, 0]` as `t → ∞`:
    suffices h0 : |Ω_inf k i + Ω_inf i k| = 0 by
      have := abs_eq_zero.mp h0; linarith
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    push Not at hpos
    let ε : ℝ := |Ω_inf k i + Ω_inf i k|
    let K_sym : ℝ := 6 * C_gr + S.C_af * (3 * C_gr + 8 * C_gr)
    have hK_sym_pos : 0 < K_sym := by positivity [S.C_af_pos]
    let t : ℝ := max R₀ (2 * K_sym / ε + 1)
    have ht_ge_R₀ : R₀ ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht_ge_R₀
    let x_t : Vec4 := spacetimePoint4 0 ![t, 0, 0]
    have hnorm_xt : euclidNorm3 (spatialProj4 x_t) = t := by
      rw [spatialProj4_spacetimePoint4]; unfold euclidNorm3 euclidNormSq3
      simp [Fin.sum_univ_three, Real.sqrt_sq (le_of_lt ht_pos)]
    have hrad_t : R₀ ≤ euclidNorm3 (spatialProj4 x_t) := by rw [hnorm_xt]; exact ht_ge_R₀
    have hb_ki := hΩ_bound k i x_t hrad_t
    have hb_ik := hΩ_bound i k x_t hrad_t
    have hsym_t := pderiv1_endKillingVec4_symm_bound S A hrad_t i k
    dsimp only at hsym_t
    rw [hnorm_xt] at hb_ki hb_ik hsym_t
    have hgr_t := hgr x_t hrad_t
    dsimp only at hgr_t
    rw [hnorm_xt] at hgr_t
    have hSZ_t : (∑ m : Fin 3, |Z x_t m.succ|) / t ^ 2 ≤ 3 * C_gr / t := by
      have h1 : (∑ m : Fin 3, |Z x_t m.succ|) ≤ 3 * (C_gr * t) := by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun m : Fin 3 => fun _ => hgr_t.1 m.succ
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
        norm_num at hs; linarith
      have hrew : 3 * C_gr / t = (3 * (C_gr * t)) / t ^ 2 := by field_simp [ne_of_gt ht_pos]
      rw [hrew]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have hSD_t : (∑ ρ : Fin 4, (|pderiv4 i.succ (fun z => Z z ρ) x_t| +
        |pderiv4 k.succ (fun z => Z z ρ) x_t|)) / t ≤ 8 * C_gr / t := by
      have h1 : (∑ ρ : Fin 4, (|pderiv4 i.succ (fun z => Z z ρ) x_t| +
          |pderiv4 k.succ (fun z => Z z ρ) x_t|)) ≤ 8 * C_gr := by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun ρ : Fin 4 => fun _ =>
          add_le_add (hgr_t.2.1 i ρ) (hgr_t.2.1 k ρ)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
        norm_num at hs; linarith
      exact div_le_div_of_nonneg_right h1 (le_of_lt ht_pos)
    have hsym_le :
        |pderiv4 i.succ (fun z => Z z k.succ) x_t + pderiv4 k.succ (fun z => Z z i.succ) x_t| ≤
          S.C_af * (3 * C_gr + 8 * C_gr) / t := by
      have hadd : (∑ m : Fin 3, |Z x_t m.succ|) / t ^ 2 +
          (∑ ρ : Fin 4, (|pderiv4 i.succ (fun z => Z z ρ) x_t| +
            |pderiv4 k.succ (fun z => Z z ρ) x_t|)) / t ≤ (3 * C_gr + 8 * C_gr) / t := by
        have : 3 * C_gr / t + 8 * C_gr / t = (3 * C_gr + 8 * C_gr) / t := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hadd (le_of_lt S.C_af_pos)
      have hrew : S.C_af * ((3 * C_gr + 8 * C_gr) / t) = S.C_af * (3 * C_gr + 8 * C_gr) / t := by
        ring
      rw [hrew] at hmul
      exact le_trans hsym_t hmul
    have hdecomp : Ω_inf k i + Ω_inf i k =
        (pderiv4 i.succ (fun z => Z z k.succ) x_t + pderiv4 k.succ (fun z => Z z i.succ) x_t) -
        (pderiv4 i.succ (fun z => Z z k.succ) x_t - Ω_inf k i) -
        (pderiv4 k.succ (fun z => Z z i.succ) x_t - Ω_inf i k) := by ring
    have hε_le : ε ≤ K_sym / t := by
      dsimp [ε]
      conv_lhs => rw [hdecomp]
      have ht1 := abs_sub
        ((pderiv4 i.succ (fun z => Z z k.succ) x_t + pderiv4 k.succ (fun z => Z z i.succ) x_t) -
          (pderiv4 i.succ (fun z => Z z k.succ) x_t - Ω_inf k i))
        (pderiv4 k.succ (fun z => Z z i.succ) x_t - Ω_inf i k)
      have ht2 := abs_sub
        (pderiv4 i.succ (fun z => Z z k.succ) x_t + pderiv4 k.succ (fun z => Z z i.succ) x_t)
        (pderiv4 i.succ (fun z => Z z k.succ) x_t - Ω_inf k i)
      have hrew : 3 * C_gr / t + 3 * C_gr / t + S.C_af * (3 * C_gr + 8 * C_gr) / t = K_sym / t := by
        dsimp [K_sym]; ring
      linarith
    have ht_gt : 2 * K_sym / ε < t :=
      lt_of_lt_of_le (by linarith) (le_max_right R₀ (2 * K_sym / ε + 1))
    have h1 : ε * t ≤ K_sym := (le_div_iff₀ ht_pos).mp hε_le
    have h2 : 2 * K_sym < ε * t := by
      have := (div_lt_iff₀ hpos).mp ht_gt
      linarith
    linarith
  -- 3. Limit and `O(r⁻¹)` decay of `Z_end^0`:
  obtain ⟨c_zero, hc_zero_bound⟩ := exists_constant_limit_of_pderiv_inv_sq4 S
    (hZ_kill.smooth 0)
    (fun x hx => congr_fun (endKillingVec4_eq_spacetimePoint4_zero S A hx) 0)
    (le_of_lt hCgr_pos)
    (fun x hr k => (hgr x hr).2.2.2 k)
  have hc_zero_eq : c_zero = 0 := by
    suffices h0 : |c_zero| = 0 from abs_eq_zero.mp h0
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    push Not at hpos
    let R₁ : ℝ := max (R₀ + 1) (6 * C_gr / |c_zero| + 1)
    have hR₁_gt_R₀ : R₀ < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR₁_gt_end : S.R_end < R₁ := lt_trans hR₀_gt_end hR₁_gt_R₀
    have hR₁_pos : 0 < R₁ := lt_trans hR₀_pos hR₁_gt_R₀
    obtain ⟨R₂, hR₂_gt_R₁, hR₂_trap⟩ := exists_end_orbit_trapping_radius4 S A hR₁_gt_end
    let y_star : Vec3 := ![R₂ + 1, 0, 0]
    have hy_mem_R₂ : y_star ∈ exteriorBall3 R₂ := by
      change R₂ ^ 2 < euclidNormSq3 y_star
      unfold euclidNormSq3; simp [y_star, Fin.sum_univ_three]
      nlinarith
    have hy_mem_end : y_star ∈ exteriorBall3 S.R_end := by
      change S.R_end ^ 2 < euclidNormSq3 y_star
      unfold euclidNormSq3; simp [y_star, Fin.sum_univ_three]
      nlinarith [S.R_end_pos]
    have hint_zero := endKillingVec4_zero_orbit_integral_eq_zero S A hy_mem_end
      (fun θ => (hR₂_trap θ y_star hy_mem_R₂).1)
    let f_orb : ℝ → ℝ := fun θ =>
      Z (spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y_star)))) 0
    have hf_cont : Continuous f_orb := by
      have h1 : Continuous (fun θ : ℝ => exteriorSpatialFlow3 S A θ (S.Φ_end y_star)) :=
        (contDiffOn_exteriorSpatialFlow3 S A).continuousOn.comp_continuous
          (continuous_id.prodMk continuous_const)
          fun θ => ⟨trivial, S.Q_end_sub_Q (S.Φ_end_maps hy_mem_end)⟩
      have h2 : Continuous (fun θ : ℝ => S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y_star))) :=
        (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.comp_continuous h1
          (fun θ => (hR₂_trap θ y_star hy_mem_R₂).1)
      have h3 : Continuous (fun θ : ℝ =>
          spacetimePoint4 0 (S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y_star)))) :=
        continuous_pi fun μ => Fin.cases continuous_const (fun i => (continuous_apply i).comp h2) μ
      exact (hZ_kill.smooth 0).continuousOn.comp_continuous h3 fun θ => by
        change spatialProj4 (spacetimePoint4 0 _) ∈ exteriorBall3 S.R_end
        rw [spatialProj4_spacetimePoint4]
        exact S.Φ_end_inv_maps (hR₂_trap θ y_star hy_mem_R₂).1
    have hf_diff_le : ∀ θ : ℝ, |f_orb θ - c_zero| ≤ 3 * C_gr / R₁ := by
      intro θ
      let y_θ : Vec3 := S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y_star))
      have hyθ_R₁ : R₁ < euclidNorm3 y_θ :=
        euclidNorm3_gt_of_mem_exteriorBall3 hR₁_pos (hR₂_trap θ y_star hy_mem_R₂).2
      have hrad_θ : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 y_θ)) := by
        rw [spatialProj4_spacetimePoint4]
        exact le_of_lt (lt_trans hR₁_gt_R₀ hyθ_R₁)
      have hb := hc_zero_bound (spacetimePoint4 0 y_θ) hrad_θ
      rw [spatialProj4_spacetimePoint4] at hb
      exact le_trans hb
        (div_le_div_of_nonneg_left (by positivity) hR₁_pos (le_of_lt hyθ_R₁))
    have h2pi_c : 2 * Real.pi * |c_zero| ≤ 2 * Real.pi * (3 * C_gr / R₁) := by
      have hint_c : (∫ _θ in (0 : ℝ)..(2 * Real.pi), c_zero) = 2 * Real.pi * c_zero := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have hsub_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (f_orb θ - c_zero)) =
          -(2 * Real.pi * c_zero) := by
        rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 (2 * Real.pi))
          intervalIntegrable_const, hint_zero, hint_c, zero_sub]
      have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun θ => f_orb θ - c_zero) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        ((hf_cont.sub continuous_const).abs.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const
        (fun θ _ => hf_diff_le θ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      rw [hsub_int, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs_int
      exact le_trans habs_int hmono
    have hc_le : |c_zero| ≤ 3 * C_gr / R₁ :=
      le_of_mul_le_mul_left h2pi_c (by positivity : (0 : ℝ) < 2 * Real.pi)
    have hR₁_gt : 6 * C_gr / |c_zero| < R₁ :=
      lt_of_lt_of_le (by linarith) (le_max_right (R₀ + 1) (6 * C_gr / |c_zero| + 1))
    have h1 : |c_zero| * R₁ ≤ 3 * C_gr := (le_div_iff₀ hR₁_pos).mp hc_le
    have h2 : 6 * C_gr < |c_zero| * R₁ := by
      have := (div_lt_iff₀ hpos).mp hR₁_gt; linarith
    linarith
  -- 4. Logarithmic radial integration `|Z_end^{i+1}(x) - (Ω_inf *ᵥ y) i| ≤ C_log * (1 + Real.log r)`:
  let Ω_norm : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, |Ω_inf i k|
  have hΩ_norm_nn : 0 ≤ Ω_norm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C_init : ℝ := (C_gr + Ω_norm) * R₀
  let C_lim : ℝ := max (3 * C_gr) (C_init + 9 * C_gr + 1)
  have hClim_pos : 0 < C_lim := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Ω_inf, C_lim, hClim_pos, hΩ_skew, fun x_end hr => ?_⟩
  let y : Vec3 := spatialProj4 x_end
  let r : ℝ := euclidNorm3 y
  have hr_ge1 : (1 : ℝ) ≤ r := le_trans hR₀_ge1 hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr_ge1
  have hx_U : x_end ∈ U := by
    change S.R_end ^ 2 < euclidNormSq3 y
    have hsq : r ^ 2 = euclidNormSq3 y := sq_euclidNorm3 y
    nlinarith [S.R_end_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k
    exact le_trans (hΩ_bound i k x_end hr)
      (div_le_div_of_nonneg_right (le_max_left (3 * C_gr) _) (le_of_lt hr_pos))
  · intro i
    let u : Vec3 := (1 / r) • y
    have hu_sq : euclidNormSq3 u = 1 := by
      dsimp [u]; rw [euclidNormSq3_smul, ← sq_euclidNorm3 y]
      change (1 / r) ^ 2 * r ^ 2 = 1; field_simp [ne_of_gt hr_pos]
    have hu_le : ∀ k : Fin 3, |u k| ≤ 1 := fun k => by
      have hsq : (u k) ^ 2 ≤ 1 := by
        rw [← hu_sq]; unfold euclidNormSq3
        exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ k)
      rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
    have hy_eq : r • u = y := by
      dsimp [u]; rw [smul_smul]; field_simp [ne_of_gt hr_pos]; exact one_smul ℝ y
    let δ_i : ℝ → ℝ := fun t =>
      Z (spacetimePoint4 0 (t • u)) i.succ - (Ω_inf.mulVec (t • u)) i
    have hδ_R₀ : |δ_i R₀| ≤ C_init := by
      have hnorm_R₀ : euclidNorm3 (spatialProj4 (spacetimePoint4 0 (R₀ • u))) = R₀ := by
        rw [spatialProj4_spacetimePoint4]; unfold euclidNorm3
        rw [euclidNormSq3_smul, hu_sq, mul_one, Real.sqrt_sq (le_of_lt hR₀_pos)]
      have hrad_R₀ : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 (R₀ • u))) := by
        rw [hnorm_R₀]
      have hZ_R₀ := (hgr (spacetimePoint4 0 (R₀ • u)) hrad_R₀).1 i.succ
      rw [hnorm_R₀] at hZ_R₀
      have hΩ_R₀ : |(Ω_inf.mulVec (R₀ • u)) i| ≤ Ω_norm * R₀ := by
        have h1 : |(Ω_inf.mulVec (R₀ • u)) i| ≤ (∑ k : Fin 3, |Ω_inf i k|) * R₀ := by
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          calc |∑ k : Fin 3, Ω_inf i k * (R₀ * u k)|
              ≤ ∑ k : Fin 3, |Ω_inf i k * (R₀ * u k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin 3, |Ω_inf i k| * R₀ :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul, abs_mul, abs_of_pos hR₀_pos]
                  have : R₀ * |u k| ≤ R₀ := by nlinarith [hu_le k]
                  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
        have h2 : (∑ k : Fin 3, |Ω_inf i k|) ≤ Ω_norm :=
          Finset.single_le_sum (f := fun j : Fin 3 => ∑ k : Fin 3, |Ω_inf j k|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hR₀_pos))
      dsimp [δ_i, C_init]
      calc |Z (spacetimePoint4 0 (R₀ • u)) i.succ - (Ω_inf.mulVec (R₀ • u)) i|
          ≤ |Z (spacetimePoint4 0 (R₀ • u)) i.succ| + |(Ω_inf.mulVec (R₀ • u)) i| := abs_sub _ _
        _ ≤ C_gr * R₀ + Ω_norm * R₀ := add_le_add hZ_R₀ hΩ_R₀
        _ = (C_gr + Ω_norm) * R₀ := by ring
    have hδ_diff : |δ_i r - δ_i R₀| ≤ 9 * C_gr * Real.log r := by
      have hδ_hd : ∀ t : ℝ, R₀ ≤ t →
          HasDerivAt δ_i
            (∑ k : Fin 3, u k *
              (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)) t ∧
          |∑ k : Fin 3, u k *
              (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)| ≤
            9 * C_gr / t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht
        have hext : t • u ∈ exteriorBall3 S.R_end := by
          change S.R_end ^ 2 < euclidNormSq3 (t • u)
          rw [euclidNormSq3_smul, hu_sq, mul_one]; nlinarith [S.R_end_pos]
        have hdZ := hasDerivAt_along_spatial_line4 S (hZ_kill.smooth i.succ) 0 u t
          (by simpa only [zero_add] using hext)
        have hdΩ : HasDerivAt (fun τ : ℝ => (Ω_inf.mulVec (τ • u)) i)
            (∑ k : Fin 3, u k * Ω_inf i k) t := by
          have hfn : (fun τ : ℝ => (Ω_inf.mulVec (τ • u)) i) =
              fun τ : ℝ => τ * (∑ k : Fin 3, u k * Ω_inf i k) := by
            ext τ
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [hfn]
          simpa using (hasDerivAt_id t).mul_const (∑ k : Fin 3, u k * Ω_inf i k)
        have hd_sub : HasDerivAt δ_i
            (∑ k : Fin 3, u k *
              (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)) t := by
          have h1 := ((by simpa only [zero_add] using hdZ :
            HasDerivAt (fun τ => Z (spacetimePoint4 0 (τ • u)) i.succ) _ t)).sub hdΩ
          convert h1 using 1
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hnorm_t : euclidNorm3 (spatialProj4 (spacetimePoint4 0 (t • u))) = t := by
          rw [spatialProj4_spacetimePoint4]; unfold euclidNorm3
          rw [euclidNormSq3_smul, hu_sq, mul_one, Real.sqrt_sq (le_of_lt ht_pos)]
        have hrad_t : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 (t • u))) := by
          rw [hnorm_t]; exact ht
        have hb :
            |∑ k : Fin 3, u k *
              (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)| ≤
              9 * C_gr / t := by
          calc |∑ k : Fin 3, u k *
                  (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)|
              ≤ ∑ k : Fin 3, |u k *
                  (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin 3, (1 * (3 * C_gr / t)) :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]
                  have hk := hΩ_bound i k _ hrad_t
                  rw [hnorm_t] at hk
                  exact mul_le_mul (hu_le k) hk (abs_nonneg _) zero_le_one
            _ = 9 * C_gr / t := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
        exact ⟨hd_sub, hb⟩
      have habs := abs_sub_le_of_deriv_le_on_Icc (hr : R₀ ≤ r)
        (f := δ_i)
        (f' := fun t => ∑ k : Fin 3, u k *
          (pderiv4 k.succ (fun z => Z z i.succ) (spacetimePoint4 0 (t • u)) - Ω_inf i k))
        (g := fun t => 9 * C_gr * Real.log t)
        (g' := fun t => 9 * C_gr / t)
        (fun t ht => (hδ_hd t ht.1).1)
        (fun t ht => by
          have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hR₀_pos ht.1)
          have h1 := (Real.hasDerivAt_log ht_ne).const_mul (9 * C_gr)
          convert h1 using 1; ring)
        (fun t ht => (hδ_hd t ht.1).2)
      have h9_R₀_nn : 0 ≤ 9 * C_gr * Real.log R₀ :=
        mul_nonneg (by positivity) (Real.log_nonneg hR₀_ge1)
      linarith
    have hZ_eq : Z x_end i.succ - (Ω_inf.mulVec y) i = δ_i r := by
      dsimp [δ_i, Z]; rw [hy_eq, congr_fun (endKillingVec4_eq_spacetimePoint4_zero S A hx_U) i.succ]
    rw [hZ_eq]
    have hsplit : δ_i r = (δ_i r - δ_i R₀) + δ_i R₀ := by ring
    have htri : |δ_i r| ≤ |δ_i r - δ_i R₀| + |δ_i R₀| := by
      have h := abs_add_le (δ_i r - δ_i R₀) (δ_i R₀)
      rwa [← hsplit] at h
    have hClim_ge : C_init + 9 * C_gr ≤ C_lim :=
      le_trans (by linarith) (le_max_right (3 * C_gr) (C_init + 9 * C_gr + 1))
    have hCinit_nn : 0 ≤ C_init := by dsimp [C_init]; positivity
    calc |δ_i r|
        ≤ 9 * C_gr * Real.log r + C_init := by linarith
      _ ≤ (C_init + 9 * C_gr) * (1 + Real.log r) := by nlinarith
      _ ≤ C_lim * (1 + Real.log r) :=
          mul_le_mul_of_nonneg_right hClim_ge (by linarith)
  · intro k
    have h1 := (hgr x_end hr).2.2.2 k
    have hC : C_gr ≤ C_lim :=
      le_trans (by linarith) (le_max_left (3 * C_gr) _)
    exact le_trans h1 (div_le_div_of_nonneg_right hC (by positivity))
  · have hb := hc_zero_bound x_end hr
    rw [hc_zero_eq, sub_zero] at hb
    exact le_trans hb
      (div_le_div_of_nonneg_right (le_max_left (3 * C_gr) _) (le_of_lt hr_pos))

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
