module

public import TruthMines.Results.VacuumShrinkingEndContinuation.SpikeSubdivision
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Pointwise Curvature Sobolev Embedding and 3-Pass Bootstrap (`PointwiseBootstrap.lean`)

Implements Proof IIa (Equations **(5)** and **(6)** of the blueprint) for
`VacuumShrinkingEndContinuation`:

1. **Slice Supremum `u_j(t)` Continuity, Volume Comparison, and Quadratic `L²` Factorization**:
   - `continuousOn_sliceCurvMax4`, `sliceCurvEnergy4_le_vol_mul_sliceCurvMax4`,
     `sliceQuadCurvL24_le_sliceCurvMax4_mul_energy`, and `sliceQuadCurvL24_symm`.
2. **Christoffel-Free 2-Step Double-Homothety Proof of Sobolev Inequality (5)
   (`sliceCurvMax4_le_sobolev4`)**:
   - 1-step segment inequality `curvNorm4_segment_le` on `Metric.closedBall (0 : Vec3) (-t)`
     derived from `directional_pderiv_genObserverNormSq4_le`;
   - shifted interior round ball `B_* = Metric.closedBall ((1 - a/(2τ)) • x₀) (a/2) ⊆ B_τ`
     covering boundary points `‖x₀‖ = τ` uniformly with diameter `a = D_t⁻¹` (`D_t = (-t)⁻¹ + H(t)`);
   - double-homothety Jacobian average `double_homothety_closedBall_avg_le`, yielding
     `u_i(t) ≤ C_sob(Λ, i) (D_t^{3/2} w_i(t) + D_t^{1/2} w_{i+1}(t) + D_t^{-1/2} w_{i+2}(t))`.
3. **Unified Weighted Deformation Power Integrals & Linear Integral Grönwall**:
   - `integral_gronwall_const_le` and `weighted_deformSq_power_integral_le`.
4. **Backward `T`-Curve Outflow Invariance and Rank-Descent (`sliceCurvMax4_descent_le`)**:
   - Backward ODE integration of `-admShiftVec4` from `t₀` to `-R` via `IsPicardLindelof` and
     barrier invariance inside `shrinkingCone4 R` from `W.lateral_outflow`.
5. **Rank-6 Scaled Induction & 3-Pass Bootstrap (`b = 1.51 → 1.03 → 0.07`) to Equation (6)
   (`exists_eps_pointwise_curv_bootstrap`)**:
   - `u₀(t) + u₁(t) + u₂(t) ≤ C_sol * (-t)^{-0.16}` for all `t ∈ [-R, 0)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TruthMines.VacuumTrappedSurfaces
open scoped Matrix ContDiff NNReal

namespace TruthMines.VacuumShrinkingEndContinuation

/-! ### 1. Euclidean Ball Volume, Slice Supremum `u_j(t)` Continuity, and `L²` Comparisons -/

/-- Euclidean volume `V₁ > 0` of the closed unit ball in `Vec3`. -/
def unitClosedBallVol3 : ℝ :=
  (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1)

lemma unitClosedBallVol3_pos : 0 < unitClosedBallVol3 := by
  unfold unitClosedBallVol3 Measure.real
  have hpos : 0 < (volume : Measure Vec3) (Metric.closedBall (0 : Vec3) 1) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : (volume : Measure Vec3) (Metric.closedBall (0 : Vec3) 1) < ⊤ :=
    (isCompact_closedBall (0 : Vec3) 1).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

lemma closedBall_vol3_eq (c : Vec3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume : Measure Vec3).real (Metric.closedBall c ρ) = ρ ^ 3 * unitClosedBallVol3 := by
  unfold unitClosedBallVol3
  have h1 := Measure.addHaar_closedBall (volume : Measure Vec3) c hρ
  have h0 := Measure.addHaar_closedBall (volume : Measure Vec3) (0 : Vec3) zero_le_one
  have hfin : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [hfin] at h1 h0
  simp only [one_pow, ENNReal.ofReal_one, one_mul] at h0
  rw [← h0] at h1
  simp [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ 3)]

/-- Unweighted Cauchy–Schwarz inequality on an arbitrary closed ball `Metric.closedBall c ρ` in `Vec3`:
`∫_{B(c, ρ)} h(x) dx ≤ √(vol B(c, ρ)) * √(∫_{B(c, ρ)} h(x)² dx)` for continuous `h`. -/
lemma closedBall_l1_le_sqrt_vol_mul_l2 (c : Vec3) {ρ : ℝ} (_hρ : 0 ≤ ρ) {h : Vec3 → ℝ}
    (hh : ContinuousOn h (Metric.closedBall c ρ)) :
    (∫ x in Metric.closedBall c ρ, h x) ≤
      Real.sqrt ((volume : Measure Vec3).real (Metric.closedBall c ρ)) *
        Real.sqrt (∫ x in Metric.closedBall c ρ, (h x) ^ 2) := by
  let S := Metric.closedBall c ρ
  let V := (volume : Measure Vec3).real S
  let A := ∫ x in S, (h x) ^ 2
  let C := ∫ x in S, h x
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  by_cases hC_le : C ≤ 0
  · exact le_trans hC_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hC_pos : 0 < C := lt_of_not_ge hC_le
    have hS_cpt : IsCompact S := isCompact_closedBall c ρ
    have hint1 : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) S volume :=
      continuousOn_const.integrableOn_compact hS_cpt
    have hinth : IntegrableOn h S volume := hh.integrableOn_compact hS_cpt
    have hinth2 : IntegrableOn (fun x => (h x) ^ 2) S volume := (hh.pow 2).integrableOn_compact hS_cpt
    have hV_pos : 0 < V := by
      by_contra hV0
      have hV_eq : V = 0 := le_antisymm (not_lt.mp hV0) hV_nn
      obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn hh
      have hle_M : C ≤ (max M 0) * V := by
        have hm := setIntegral_mono_on hinth
          (continuousOn_const.integrableOn_compact hS_cpt) measurableSet_closedBall
          (g := fun _ : Vec3 => max M 0)
          fun x hx => le_trans (le_abs_self _)
            (le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left M 0))
        simpa [C, V, smul_eq_mul, mul_comm] using hm
      rw [hV_eq, mul_zero] at hle_M
      linarith
    have hquad : 0 ≤ (C / V) ^ 2 * V - 2 * (C / V) * C + A := by
      have hnn : 0 ≤ ∫ x in S, (C / V - h x) ^ 2 :=
        setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
      have hexp : (∫ x in S, (C / V - h x) ^ 2) = (C / V) ^ 2 * V - 2 * (C / V) * C + A := by
        have hfn : (fun x => (C / V - h x) ^ 2) =
            fun x => (((C / V) ^ 2 * (1 : ℝ)) - ((2 * (C / V)) * h x)) + (h x) ^ 2 := by
          ext x; ring
        have hadd := integral_add
          ((hint1.const_mul ((C / V) ^ 2)).sub (hinth.const_mul (2 * (C / V)))) hinth2
        have hsub := integral_sub (hint1.const_mul ((C / V) ^ 2)) (hinth.const_mul (2 * (C / V)))
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [hfn, hadd, hsub, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        have h1 : (∫ _ in S, (1 : ℝ)) = V := by
          simp [V, smul_eq_mul]
        rw [h1]
      linarith
    have hC2_le : C ^ 2 ≤ V * A := by
      have hm := mul_le_mul_of_nonneg_left hquad hV_pos.le
      have hsim : V * ((C / V) ^ 2 * V - 2 * (C / V) * C + A) = V * A - C ^ 2 := by
        field_simp [hV_pos.ne']; ring
      nlinarith
    change C ≤ Real.sqrt V * Real.sqrt A
    rw [← Real.sqrt_mul hV_nn, ← Real.sqrt_sq hC_pos.le]
    exact Real.sqrt_le_sqrt hC2_le

lemma curvNorm4_continuousOn_slice {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    ContinuousOn (fun x : Vec3 => curvNorm4 (dev.pullbackMetric Φ) j (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) := by
  let g4 := dev.pullbackMetric Φ
  obtain ⟨_, hcone_sub, _, _, _, _, _⟩ := windowAdmOpen4_props dev W
  have hS_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j).1
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := by
    intro x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact hcone_sub ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  simp_rw [curvNorm4_eq_sqrt]
  exact (hS_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm).sqrt

lemma curvNorm4_le_sliceCurvMax4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ))
    {x : Vec3} (hx : x ∈ Metric.closedBall (0 : Vec3) (-t)) :
    curvNorm4 (dev.pullbackMetric Φ) j (mkSpacetimePt4 t x) ≤
      sliceCurvMax4 (dev.pullbackMetric Φ) j t := by
  unfold sliceCurvMax4
  have hbdd : BddAbove
      ((fun y : Vec3 => curvNorm4 (dev.pullbackMetric Φ) j (mkSpacetimePt4 t y)) ''
        Metric.closedBall 0 (-t)) :=
    ((isCompact_closedBall (0 : Vec3) (-t)).image_of_continuousOn
      (curvNorm4_continuousOn_slice dev W j ht)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

lemma sliceCurvMax4_nonneg {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    0 ≤ sliceCurvMax4 (dev.pullbackMetric Φ) j t := by
  have h0 : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (-t) :=
    Metric.mem_closedBall_self (neg_pos.mpr ht.2).le
  exact le_trans (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _)
    (curvNorm4_le_sliceCurvMax4 dev W j ht h0)

/-- Continuity of `t ↦ sliceCurvMax4 (dev.pullbackMetric Φ) j t` on `[-R, -r]` (`0 < r ≤ R`). -/
lemma continuousOn_sliceCurvMax4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {r : ℝ} (hr_pos : 0 < r) (_hr_le : r ≤ R) :
    ContinuousOn (sliceCurvMax4 (dev.pullbackMetric Φ) j) (Icc (-R) (-r)) := by
  let g4 := dev.pullbackMetric Φ
  obtain ⟨_, hcone_sub, _, _, _, _, _⟩ := windowAdmOpen4_props dev W
  have hS_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j).1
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
  have hparam_maps : MapsTo param (I ×ˢ B₁) (windowAdmOpen4 W) := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht_pos : 0 < -t := by linarith [ht.2, hr_pos]
    have hu_le : ‖u‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall] using hu
    refine hcone_sub ⟨by simpa [param] using ht.1, ?_, ?_⟩
    · simp only [param, mkSpacetimePt4_zero]; linarith [ht.2, hr_pos]
    · simp only [param, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      nlinarith
  let F : ℝ × Vec3 → ℝ := fun z => curvNorm4 g4 j (param z)
  have hF_cont : ContinuousOn F (I ×ˢ B₁) := by
    have hfn : F = fun z => Real.sqrt (curvNormSq4 g4 j (param z)) := by
      ext z; exact curvNorm4_eq_sqrt g4 j (param z)
    rw [hfn]
    exact (hS_cd.continuousOn.comp hparam_cont.continuousOn hparam_maps).sqrt
  have hF_unif : UniformContinuousOn F (I ×ˢ B₁) :=
    (isCompact_Icc.prod hB₁_comp).uniformContinuousOn_of_continuous hF_cont
  have hU_eq : ∀ t ∈ I,
      sliceCurvMax4 g4 j t = sSup ((fun u : Vec3 => F (t, u)) '' B₁) := by
    intro t ht
    unfold sliceCurvMax4
    rw [hball_eq t ht, ← image_comp]
    rfl
  have hF_slice_bdd : ∀ t ∈ I, BddAbove ((fun u : Vec3 => F (t, u)) '' B₁) := by
    intro t ht
    have hslice_cont : ContinuousOn (fun u : Vec3 => F (t, u)) B₁ :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨ht, hu⟩)
    exact (hB₁_comp.image_of_continuousOn hslice_cont).bddAbove
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  rw [Metric.uniformContinuousOn_iff] at hF_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_unif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t₂ ht₂ hdist => ?_⟩
  rw [Real.dist_eq, hU_eq t₂ ht₂, hU_eq t₁ ht₁]
  have hhalf_lt : ε / 2 < ε := half_lt_self hε
  have hle_12 : sSup ((fun u : Vec3 => F (t₂, u)) '' B₁) -
      sSup ((fun u : Vec3 => F (t₁, u)) '' B₁) ≤ ε / 2 := by
    rw [sub_le_iff_le_add]
    refine csSup_le (hB₁_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hd : dist (t₂, u) (t₁, u) < δ := by
      simpa [Prod.dist_eq, dist_self] using hdist
    have hclose := Real.dist_eq (F (t₂, u)) (F (t₁, u)) ▸ hδ (t₂, u) ⟨ht₂, hu⟩ (t₁, u) ⟨ht₁, hu⟩ hd
    have h1 : F (t₂, u) ≤ F (t₁, u) + ε / 2 := by linarith [(abs_lt.mp hclose).2]
    have h2 : F (t₁, u) ≤ sSup ((fun v : Vec3 => F (t₁, v)) '' B₁) :=
      le_csSup (hF_slice_bdd t₁ ht₁) ⟨u, hu, rfl⟩
    linarith
  have hle_21 : sSup ((fun u : Vec3 => F (t₁, u)) '' B₁) -
      sSup ((fun u : Vec3 => F (t₂, u)) '' B₁) ≤ ε / 2 := by
    rw [sub_le_iff_le_add]
    refine csSup_le (hB₁_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hd : dist (t₁, u) (t₂, u) < δ := by
      rw [dist_comm] at hdist
      simpa [Prod.dist_eq, dist_self] using hdist
    have hclose := Real.dist_eq (F (t₁, u)) (F (t₂, u)) ▸ hδ (t₁, u) ⟨ht₁, hu⟩ (t₂, u) ⟨ht₂, hu⟩ hd
    have h1 : F (t₁, u) ≤ F (t₂, u) + ε / 2 := by linarith [(abs_lt.mp hclose).2]
    have h2 : F (t₂, u) ≤ sSup ((fun v : Vec3 => F (t₂, v)) '' B₁) :=
      le_csSup (hF_slice_bdd t₂ ht₂) ⟨u, hu, rfl⟩
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Slice volume bound `w_j(t) ≤ √V₁ * Λ * (-t)^{3/2} * u_j(t)` on `[-R, 0)`. -/
lemma sliceCurvEnergy4_le_vol_mul_sliceCurvMax4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    sliceCurvEnergy4 g4 j t ≤
      Real.sqrt unitClosedBallVol3 * Λ * ((-t) * Real.sqrt (-t)) * sliceCurvMax4 g4 j t := by
  intro g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  obtain ⟨_, hcone_sub, hvac, _, _, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hS_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j).1
  have hslice_cone : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ shrinkingCone4 R := by
    intro x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := fun x hx => hcone_sub (hslice_cone x hx)
  obtain ⟨u_max, hu_max_eq⟩ : ∃ u : ℝ, u = sliceCurvMax4 g4 j t := ⟨_, rfl⟩
  rw [← hu_max_eq]
  have hu_nn : 0 ≤ u_max := hu_max_eq ▸ sliceCurvMax4_nonneg dev W j ht
  have hint_lhs : IntegrableOn
      (fun x : Vec3 => curvNormSq4 g4 j (mkSpacetimePt4 t x) *
        sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume := by
    have hc1 := hS_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
    have hc2 := hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
    exact (hc1.mul hc2).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
  have hint_rhs : IntegrableOn (fun _ : Vec3 => u_max ^ 2 * Λ ^ 2)
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
  have hsq_le : sliceCurvEnergySq4 g4 j t ≤
      (Real.sqrt unitClosedBallVol3 * Λ * ((-t) * Real.sqrt (-t)) * u_max) ^ 2 := by
    have hm := setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun x hx => by
      have hp_cone := hslice_cone x hx
      have hp_adm := hslice_adm x hx
      have hS_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1
        (iteratedCovRiemannGen4 g4 j (mkSpacetimePt4 t x))
      have hF_le : curvNorm4 g4 j (mkSpacetimePt4 t x) ≤ u_max :=
        hu_max_eq ▸ curvNorm4_le_sliceCurvMax4 dev W j ht hx
      have hS_le : curvNormSq4 g4 j (mkSpacetimePt4 t x) ≤ u_max ^ 2 := by
        rw [← curvNorm4_sq g4 j _ hS_nn]
        exact pow_le_pow_left₀ (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _) hF_le 2
      have hdens_le := (sliceSpatialDensity4_bounds dev hΛ W hp_cone).2
      exact mul_le_mul hS_le hdens_le (Real.sqrt_nonneg _) (sq_nonneg u_max)
    unfold sliceCurvEnergySq4
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, closedBall_vol3_eq (0 : Vec3) hτ_pos.le] at hm
    have hrhs_eq : ((-t) ^ 3 * unitClosedBallVol3) * (u_max ^ 2 * Λ ^ 2) =
        (Real.sqrt unitClosedBallVol3 * Λ * ((-t) * Real.sqrt (-t)) * u_max) ^ 2 := by
      have hV_nn : 0 ≤ unitClosedBallVol3 := unitClosedBallVol3_pos.le
      calc ((-t) ^ 3 * unitClosedBallVol3) * (u_max ^ 2 * Λ ^ 2)
          = unitClosedBallVol3 * Λ ^ 2 * ((-t) ^ 2 * (-t)) * u_max ^ 2 := by ring
        _ = (Real.sqrt unitClosedBallVol3) ^ 2 * Λ ^ 2 *
              ((-t) ^ 2 * (Real.sqrt (-t)) ^ 2) * u_max ^ 2 := by
            rw [Real.sq_sqrt hV_nn, Real.sq_sqrt hτ_pos.le]
        _ = (Real.sqrt unitClosedBallVol3 * Λ * ((-t) * Real.sqrt (-t)) * u_max) ^ 2 := by ring
    rwa [hrhs_eq] at hm
  have hrhs_nn : 0 ≤ Real.sqrt unitClosedBallVol3 * Λ * ((-t) * Real.sqrt (-t)) * u_max :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hΛ_pos.le)
      (mul_nonneg hτ_pos.le (Real.sqrt_nonneg _))) hu_nn
  have hrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq hrhs_nn] at hrt
  unfold sliceCurvEnergy4
  exact hrt

lemma sliceQuadCurvL24_symm (g4 : Sym2Field4) (i k : ℕ) (t : ℝ) :
    sliceQuadCurvL24 g4 i k t = sliceQuadCurvL24 g4 k i t := by
  unfold sliceQuadCurvL24
  apply congrArg Real.sqrt
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  ring

/-- Factorization `sliceQuadCurvL24 g4 i k t ≤ u_i(t) * w_k(t)` on `[-R, 0)`. -/
lemma sliceQuadCurvL24_le_sliceCurvMax4_mul_energy {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (i k : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    sliceQuadCurvL24 g4 i k t ≤ sliceCurvMax4 g4 i t * sliceCurvEnergy4 g4 k t := by
  intro g4
  obtain ⟨_, hcone_sub, hvac, _, _, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hSi_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W i).1
  have hSk_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W k).1
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := by
    intro x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact hcone_sub ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  let u_i := sliceCurvMax4 g4 i t
  have hui_nn : 0 ≤ u_i := sliceCurvMax4_nonneg dev W i ht
  have hci := hSi_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hck := hSk_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hcd := hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hint_l : IntegrableOn
      (fun x : Vec3 => (curvNormSq4 g4 i (mkSpacetimePt4 t x) *
        curvNormSq4 g4 k (mkSpacetimePt4 t x)) * sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    ((hci.mul hck).mul hcd).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
  have hint_r : IntegrableOn
      (fun x : Vec3 => u_i ^ 2 * (curvNormSq4 g4 k (mkSpacetimePt4 t x) *
        sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_const.mul (hck.mul hcd)).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hm := setIntegral_mono_on hint_l hint_r measurableSet_closedBall fun x hx => by
    have hp_adm := hslice_adm x hx
    have hunit := (hpt_adm _ hp_adm).2.1
    have hSi_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit
      (iteratedCovRiemannGen4 g4 i (mkSpacetimePt4 t x))
    have hSk_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit
      (iteratedCovRiemannGen4 g4 k (mkSpacetimePt4 t x))
    have hF_le := curvNorm4_le_sliceCurvMax4 dev W i ht hx
    have hSi_le : curvNormSq4 g4 i (mkSpacetimePt4 t x) ≤ u_i ^ 2 := by
      rw [← curvNorm4_sq g4 i _ hSi_nn]
      exact pow_le_pow_left₀ (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _) hF_le 2
    have hprod_nn : 0 ≤ curvNormSq4 g4 k (mkSpacetimePt4 t x) *
        sliceSpatialDensity4 g4 (mkSpacetimePt4 t x) :=
      mul_nonneg hSk_nn (Real.sqrt_nonneg _)
    calc (curvNormSq4 g4 i (mkSpacetimePt4 t x) * curvNormSq4 g4 k (mkSpacetimePt4 t x)) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)
        = curvNormSq4 g4 i (mkSpacetimePt4 t x) *
            (curvNormSq4 g4 k (mkSpacetimePt4 t x) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) := by ring
      _ ≤ u_i ^ 2 * (curvNormSq4 g4 k (mkSpacetimePt4 t x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) :=
          mul_le_mul_of_nonneg_right hSi_le hprod_nn
  rw [MeasureTheory.integral_const_mul] at hm
  dsimp only [u_i] at hm hui_nn
  unfold sliceQuadCurvL24 sliceCurvEnergy4 sliceCurvEnergySq4
  rw [← Real.sqrt_sq hui_nn, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hm

/-! ### 2. 1-Step Segment Inequality, Double Homothety, and Sobolev Inequality (5) -/

/-- **1-Step Straight-Segment Curvature Norm Inequality**:
On `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`Λ ≥ 2`), for any `t ∈ [-R, 0)`, rank `k : ℕ`, and
`p, q ∈ Metric.closedBall (0 : Vec3) (-t)`,
`|F_k(t, p)|_{G_T} ≤ |F_k(t, q)|_{G_T} +
   Λ ‖q - p‖ ∫₀¹ (|F_{k+1}(t, (1-θ)p + θq)|_{G_T} + (2k + 8) H(t) |F_k(t, (1-θ)p + θq)|_{G_T}) dθ`. -/
lemma curvNorm4_segment_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ))
    {p q : Vec3} (hp : p ∈ Metric.closedBall (0 : Vec3) (-t))
    (hq : q ∈ Metric.closedBall (0 : Vec3) (-t)) :
    let g4 := dev.pullbackMetric Φ
    let H := windowDeformationMax4 dev Φ t
    curvNorm4 g4 k (mkSpacetimePt4 t p) ≤
      curvNorm4 g4 k (mkSpacetimePt4 t q) +
        Λ * ‖q - p‖ * ∫ θ in (0 : ℝ)..1,
          (curvNorm4 g4 (k + 1) (mkSpacetimePt4 t ((1 - θ) • p + θ • q)) +
            (2 * (k : ℝ) + 8) * H *
              curvNorm4 g4 k (mkSpacetimePt4 t ((1 - θ) • p + θ • q))) := by
  intro g4 H
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hS_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W k).1
  have hslice_cone : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ shrinkingCone4 R := by
    intro x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := fun x hx => hcone_sub (hslice_cone x hx)
  have hH_bdd : BddAbove
      ((fun y : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 t y)) ''
        Metric.closedBall 0 (-t)) := by
    have hadm_cont := (contDiffOn_adm_fields4 W.chart.open_target
      (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target)
      (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
    have hslice_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
        mkSpacetimePt4 t x ∈ W.chart.target ∩ {x0 | 0 < (admSpatialBlock4 g4 x0).det} :=
      fun x hx => ⟨(hslice_adm x hx).1, (hslice_adm x hx).2.det_pos⟩
    exact ((isCompact_closedBall (0 : Vec3) (-t)).image_of_continuousOn
      (hadm_cont.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_det)).bddAbove
  have hH_nn : 0 ≤ H := by
    have h0_mem : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (-t) :=
      Metric.mem_closedBall_self hτ_pos.le
    exact le_trans (Real.sqrt_nonneg _) (le_csSup hH_bdd ⟨0, h0_mem, rfl⟩)
  by_cases hpq : q = p
  · subst hpq
    simp
  · have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    let seg : ℝ → Vec3 := fun θ => (1 - θ) • p + θ • q
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_mem : ∀ θ ∈ Icc (0 : ℝ) 1, seg θ ∈ Metric.closedBall (0 : Vec3) (-t) := by
      intro θ hθ
      exact convex_closedBall (0 : Vec3) (-t) hp hq (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    let pt4 : ℝ → SpacetimePt4 := fun θ => mkSpacetimePt4 t (seg θ)
    have hpt4_deriv : ∀ θ : ℝ,
        HasDerivAt pt4 (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) θ := by
      intro θ
      have hfn : pt4 = fun u : ℝ =>
          t • basisE4 0 + ∑ i : Fin 3, ((1 - u) * p i + u * q i) • basisE4 (spatialIdx4 i) := by
        ext u μ
        rw [show pt4 u = mkSpacetimePt4 t (seg u) from rfl, mkSpacetimePt4_eq_basis_sum]
        simp [seg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hfn]
      have hsum : HasDerivAt
          (fun u : ℝ => ∑ i : Fin 3, ((1 - u) * p i + u * q i) • basisE4 (spatialIdx4 i))
          (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) θ := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hlin : HasDerivAt (fun u : ℝ => (1 - u) * p i + u * q i) (q i - p i) θ := by
          have h1 : HasDerivAt (fun u : ℝ => (1 - u) * p i) (-1 * p i) θ :=
            ((hasDerivAt_id θ).const_sub (1 : ℝ)).mul_const (p i)
          have h2 : HasDerivAt (fun u : ℝ => u * q i) (1 * q i) θ :=
            (hasDerivAt_id θ).mul_const (q i)
          have h3 : HasDerivAt (fun u : ℝ => (1 - u) * p i + u * q i) (-1 * p i + 1 * q i) θ :=
            h1.add h2
          have hd_eq : -1 * p i + 1 * q i = q i - p i := by ring
          rwa [hd_eq] at h3
        exact hlin.smul_const (basisE4 (spatialIdx4 i))
      have htot := (hasDerivAt_const θ (t • basisE4 0)).add hsum
      rw [zero_add] at htot
      exact htot
    let g_int : ℝ → ℝ := fun θ =>
      curvNorm4 g4 (k + 1) (pt4 θ) + (2 * (k : ℝ) + 8) * H * curvNorm4 g4 k (pt4 θ)
    have hg_cont : ContinuousOn g_int (Icc (0 : ℝ) 1) := by
      have hc1 := (curvNorm4_continuousOn_slice dev W (k + 1) ht).comp hseg_cont.continuousOn hseg_mem
      have hc0 := (curvNorm4_continuousOn_slice dev W k ht).comp hseg_cont.continuousOn hseg_mem
      exact hc1.add (continuousOn_const.mul hc0)
    -- Pointwise derivative bound along `[0, 1]` via `directional_pderiv_genObserverNormSq4_le`.
    let v_dir : Fin 4 → ℝ := fun μ =>
      if hμ : μ = 0 then 0 else q ⟨μ.val - 1, by omega⟩ - p ⟨μ.val - 1, by omega⟩
    have hv_norm : ∀ θ ∈ Icc (0 : ℝ) 1,
        Real.sqrt (dotProduct v_dir
          ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) ≤
        Λ * ‖q - p‖ := by
      intro θ hθ
      have hcone := hslice_cone (seg θ) (hseg_mem θ hθ)
      let v_unit : Fin 4 → ℝ := fun μ => ‖q - p‖⁻¹ * v_dir μ
      have hvu_le : Real.sqrt (dotProduct v_unit
          ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_unit)) ≤ Λ := by
        refine (adm_unitObserverMetric4_coord_bounds dev hΛ W hcone).2.2.1 v_unit
          (by simp [v_unit, v_dir]) ?_
        have hvi : ∀ i : Fin 3, v_unit (spatialIdx4 i) = (q i - p i) / ‖q - p‖ := by
          intro i; fin_cases i <;> simp [v_unit, v_dir, spatialIdx4, div_eq_inv_mul]
        simp_rw [hvi, div_pow, ← Finset.sum_div]
        have hsq : (∑ i : Fin 3, (q i - p i) ^ 2) = ‖q - p‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Real.norm_eq_abs, sq_abs]
        rw [hsq, div_self (pow_ne_zero 2 hqp_pos.ne')]
      have hquad_scale :
          dotProduct v_dir
            ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir) =
          ‖q - p‖ ^ 2 * dotProduct v_unit
            ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_unit) := by
        have hv_eq : ∀ μ : Fin 4, v_dir μ = ‖q - p‖ * v_unit μ := fun μ => by
          dsimp [v_unit]; rw [← mul_assoc, mul_inv_cancel₀ hqp_pos.ne', one_mul]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hv_eq]
        ring
      rw [hquad_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqp_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hvu_le hqp_pos.le
    have hS_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun u => curvNormSq4 g4 k (pt4 u))
          (∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)) θ ∧
        |∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)| ≤
          2 * Λ * ‖q - p‖ * curvNorm4 g4 k (pt4 θ) * g_int θ := by
      intro θ hθ
      have hx_mem := hseg_mem θ hθ
      have hp_cone := hslice_cone (seg θ) hx_mem
      have hp_adm := hslice_adm (seg θ) hx_mem
      have hS_diff : DifferentiableAt ℝ (curvNormSq4 g4 k) (pt4 θ) :=
        ((hS_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hcomp : HasDerivAt (fun u => curvNormSq4 g4 k (pt4 u))
          (fderiv ℝ (curvNormSq4 g4 k) (pt4 θ)
            (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i))) θ :=
        hS_diff.hasFDerivAt.comp_hasDerivAt θ (hpt4_deriv θ)
      have hfderiv_eq :
          fderiv ℝ (curvNormSq4 g4 k) (pt4 θ)
            (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) =
          ∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        rfl
      rw [hfderiv_eq] at hcomp
      refine ⟨hcomp, ?_⟩
      have hT_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun x0 => admObserverVec4 g4 x0 μ) (pt4 θ) :=
        fun μ => (((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hFk_cd : ∀ I : Fin (k + 4) → Fin 4,
          ContDiffOn ℝ 1 (fun x0 => iteratedCovRiemannGen4 g4 k x0 I) (windowAdmOpen4 W) :=
        contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian k 1
          (fun a b => (hg4_cd a b).of_le (by simp))
      have hFk_diff : ∀ I : Fin (k + 4) → Fin 4,
          DifferentiableAt ℝ (fun x0 => iteratedCovRiemannGen4 g4 k x0 I) (pt4 θ) :=
        fun I => ((hFk_cd I).contDiffAt (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hunit := (hpt_adm _ hp_adm).2.1
      have hdir := directional_pderiv_genObserverNormSq4_le hU_adm
        (fun a b => (hg4_cd a b).of_le (WithTop.coe_le_coe.mpr le_top))
        hvac.lorentzian hp_adm hT_diff hunit hFk_diff v_dir
      rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hdir
      have hv_sum_eq :
          (∑ lam : Fin 4, v_dir lam * pderivE4 lam (curvNormSq4 g4 k) (pt4 θ)) =
            ∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ) := by
        simp [Fin.sum_univ_four, Fin.sum_univ_three, v_dir, spatialIdx4]
      change |∑ lam : Fin 4, v_dir lam * pderivE4 lam (curvNormSq4 g4 k) (pt4 θ)| ≤ _ at hdir
      rw [hv_sum_eq] at hdir
      have hd' :
          |∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)| ≤
            2 * Real.sqrt (dotProduct v_dir
                ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) *
              curvNorm4 g4 (k + 1) (pt4 θ) * curvNorm4 g4 k (pt4 θ) +
            (4 * ((k + 4 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_dir
                ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) *
              observerDeformationNorm4 g4 (pt4 θ) * (curvNorm4 g4 k (pt4 θ)) ^ 2 := by
        simpa [curvNorm4, iteratedCovRiemannGen4_succ] using hdir
      have hdef_le : observerDeformationNorm4 g4 (pt4 θ) ≤ H :=
        le_csSup hH_bdd ⟨seg θ, hx_mem, rfl⟩
      have hFk_nn : 0 ≤ curvNorm4 g4 k (pt4 θ) := by
        rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
      have hFk1_nn : 0 ≤ curvNorm4 g4 (k + 1) (pt4 θ) := by
        rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
      have hvn := hv_norm θ hθ
      have ht1 : 2 * Real.sqrt (dotProduct v_dir
            ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) *
          curvNorm4 g4 (k + 1) (pt4 θ) * curvNorm4 g4 k (pt4 θ) ≤
          2 * (Λ * ‖q - p‖) * curvNorm4 g4 (k + 1) (pt4 θ) * curvNorm4 g4 k (pt4 θ) := by
        have hm := mul_le_mul_of_nonneg_right hvn (mul_nonneg hFk1_nn hFk_nn)
        linarith
      have ht2 : (4 * ((k + 4 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_dir
            ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) *
          observerDeformationNorm4 g4 (pt4 θ) * (curvNorm4 g4 k (pt4 θ)) ^ 2 ≤
          (4 * ((k : ℝ) + 4)) * (Λ * ‖q - p‖) * H * (curvNorm4 g4 k (pt4 θ)) ^ 2 := by
        have hp1 : Real.sqrt (dotProduct v_dir
              ((unitObserverMetric4 g4 (pt4 θ) (admObserverVec4 g4 (pt4 θ))).mulVec v_dir)) *
            observerDeformationNorm4 g4 (pt4 θ) ≤ (Λ * ‖q - p‖) * H :=
          mul_le_mul hvn hdef_le (Real.sqrt_nonneg _) (mul_nonneg hΛ_pos.le hqp_pos.le)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 4 * ((k : ℝ) + 4)))
          (sq_nonneg (curvNorm4 g4 k (pt4 θ)))
        push_cast at hd' ⊢
        linarith
      dsimp only [g_int]
      have hcomb_eq :
          2 * (Λ * ‖q - p‖) * curvNorm4 g4 (k + 1) (pt4 θ) * curvNorm4 g4 k (pt4 θ) +
            (4 * ((k : ℝ) + 4)) * (Λ * ‖q - p‖) * H * (curvNorm4 g4 k (pt4 θ)) ^ 2 =
          2 * Λ * ‖q - p‖ * curvNorm4 g4 k (pt4 θ) *
            (curvNorm4 g4 (k + 1) (pt4 θ) + (2 * (k : ℝ) + 8) * H * curvNorm4 g4 k (pt4 θ)) := by ring
      have hd'' : |∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)| ≤
          2 * (Λ * ‖q - p‖) * curvNorm4 g4 (k + 1) (pt4 θ) * curvNorm4 g4 k (pt4 θ) +
            (4 * ((k : ℝ) + 4)) * (Λ * ‖q - p‖) * H * (curvNorm4 g4 k (pt4 θ)) ^ 2 := by
        push_cast at hd' ht2
        exact le_trans hd' (add_le_add ht1 ht2)
      rwa [hcomb_eq] at hd''
    -- Regularize with `ε > 0` and eliminate `ε` via `le_of_forall_pos_le_add`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let clamp01 : ℝ → ℝ := fun u => max 0 (min u 1)
    have hclamp_cont : Continuous clamp01 := continuous_const.max (continuous_id.min continuous_const)
    have hclamp_mem : ∀ u : ℝ, clamp01 u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hclamp_id : ∀ u ∈ Icc (0 : ℝ) 1, clamp01 u = u := fun u hu => by
      dsimp [clamp01]; rw [min_eq_left hu.2, max_eq_right hu.1]
    let g_ext : ℝ → ℝ := fun u => g_int (clamp01 u)
    have hg_ext_cont : Continuous g_ext := hg_cont.comp_continuous hclamp_cont hclamp_mem
    let ψ : ℝ → ℝ := fun θ => Real.sqrt (curvNormSq4 g4 k (pt4 θ) + ε ^ 2)
    let Φ_ant : ℝ → ℝ := fun θ => ψ θ + Λ * ‖q - p‖ * ∫ u in (0 : ℝ)..θ, g_ext u
    have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
      have hc := hS_cd.continuousOn.comp
        ((continuous_mkSpacetimePt4_slice t).comp hseg_cont).continuousOn
        (fun θ hθ => hslice_adm (seg θ) (hseg_mem θ hθ))
      exact (hc.add continuousOn_const).sqrt
    have hI_deriv : ∀ θ : ℝ, HasDerivAt (fun v => ∫ u in (0 : ℝ)..v, g_ext u) (g_ext θ) θ :=
      fun θ => intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable 0 θ)
        (hg_ext_cont.stronglyMeasurableAtFilter volume (nhds θ)) hg_ext_cont.continuousAt
    have hΦ_cont : ContinuousOn Φ_ant (Icc (0 : ℝ) 1) :=
      hψ_cont.add (continuousOn_const.mul
        ((continuous_iff_continuousAt.mpr fun θ => (hI_deriv θ).continuousAt).continuousOn))
    have hΦ_mono : MonotoneOn Φ_ant (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun θ =>
          (∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)) /
            (2 * ψ θ) + Λ * ‖q - p‖ * g_ext θ)
        (convex_Icc (0 : ℝ) 1) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        intro θ hθ
        have hcc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
        have hp_adm := hslice_adm (seg θ) (hseg_mem θ hcc)
        have hS_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1
          (iteratedCovRiemannGen4 g4 k (pt4 θ))
        have hpos_rad : curvNormSq4 g4 k (pt4 θ) + ε ^ 2 ≠ 0 :=
          ne_of_gt (add_pos_of_nonneg_of_pos hS_nn (sq_pos_of_pos hε))
        have hd_ψ := ((hS_deriv θ hcc).1.add_const (ε ^ 2)).sqrt hpos_rad
        exact (hd_ψ.add ((hI_deriv θ).const_mul (Λ * ‖q - p‖))).hasDerivWithinAt
      · rw [interior_Icc]
        intro θ hθ
        have hcc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
        have hp_adm := hslice_adm (seg θ) (hseg_mem θ hcc)
        have hS_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1
          (iteratedCovRiemannGen4 g4 k (pt4 θ))
        have hψ_pos : 0 < ψ θ :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hS_nn (sq_pos_of_pos hε))
        have hFk_le_ψ : curvNorm4 g4 k (pt4 θ) ≤ ψ θ := by
          rw [curvNorm4_eq_sqrt]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hg_nn : 0 ≤ g_int θ := by
          dsimp [g_int]
          have h0 : 0 ≤ curvNorm4 g4 k (pt4 θ) := by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
          have h1 : 0 ≤ curvNorm4 g4 (k + 1) (pt4 θ) := by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
          positivity
        have hg_eq : g_ext θ = g_int θ := by dsimp [g_ext]; rw [hclamp_id θ hcc]
        rw [hg_eq]
        have hnum_ge : -(2 * ψ θ * (Λ * ‖q - p‖ * g_int θ)) ≤
            ∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ) := by
          have habs := (abs_le.mp (hS_deriv θ hcc).2).1
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hFk_le_ψ (by positivity : 0 ≤ 2 * Λ * ‖q - p‖)) hg_nn
          linarith
        have hdiv : -(Λ * ‖q - p‖ * g_int θ) ≤
            (∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 k) (pt4 θ)) /
              (2 * ψ θ) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * ψ θ)]
          linarith
        linarith
    have h01 := hΦ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [Φ_ant, ψ] at h01
    rw [intervalIntegral.integral_same, mul_zero, add_zero] at h01
    have hint_eq : (∫ u in (0 : ℝ)..1, g_ext u) = ∫ u in (0 : ℝ)..1, g_int u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      dsimp [g_ext]; rw [hclamp_id u hu]
    rw [hint_eq] at h01
    have hpt0 : pt4 0 = mkSpacetimePt4 t p := by simp [pt4, seg]
    have hpt1 : pt4 1 = mkSpacetimePt4 t q := by simp [pt4, seg]
    rw [hpt0, hpt1] at h01
    have hp_le : curvNorm4 g4 k (mkSpacetimePt4 t p) ≤
        Real.sqrt (curvNormSq4 g4 k (mkSpacetimePt4 t p) + ε ^ 2) := by
      rw [curvNorm4_eq_sqrt]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hq_le : Real.sqrt (curvNormSq4 g4 k (mkSpacetimePt4 t q) + ε ^ 2) ≤
        curvNorm4 g4 k (mkSpacetimePt4 t q) + ε := by
      have hq_adm := hslice_adm q hq
      have hSq_nn := genObserverNormSq4_nonneg hvac.lorentzian hq_adm (hpt_adm _ hq_adm).2.1
        (iteratedCovRiemannGen4 g4 k (mkSpacetimePt4 t q))
      have hFq_nn : 0 ≤ curvNorm4 g4 k (mkSpacetimePt4 t q) := by
        rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
      rw [← Real.sqrt_sq (add_nonneg hFq_nn hε.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, curvNorm4_sq g4 k _ hSq_nn]
      nlinarith
    dsimp [g_int, pt4, seg] at h01
    linarith

/-- Shifted interior closed ball `B_* = Metric.closedBall ((1 - a / (2 τ)) • x₀) (a / 2)` inside
`Metric.closedBall (0 : Vec3) τ` (`0 < a ≤ τ`): contains `x₀`, lies inside `closedBall 0 τ`, and
has diameter `≤ a`. -/
lemma shifted_interior_closedBall_props {τ a : ℝ} (hτ : 0 < τ) (ha_pos : 0 < a) (ha_le : a ≤ τ)
    {x₀ : Vec3} (hx₀ : x₀ ∈ Metric.closedBall (0 : Vec3) τ) :
    let c := (1 - a / (2 * τ)) • x₀
    let R_s := a / 2
    x₀ ∈ Metric.closedBall c R_s ∧
    Metric.closedBall c R_s ⊆ Metric.closedBall (0 : Vec3) τ ∧
    (∀ y ∈ Metric.closedBall c R_s, ∀ w ∈ Metric.closedBall c R_s, ‖w - y‖ ≤ a) := by
  intro c R_s
  have hx₀_le : ‖x₀‖ ≤ τ := by simpa [Metric.mem_closedBall] using hx₀
  have hdiv_le : a / (2 * τ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc_coeff_nn : 0 ≤ 1 - a / (2 * τ) := by linarith
  have ha_div_nn : 0 ≤ a / (2 * τ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : x₀ - c = (a / (2 * τ)) • x₀ := by
      dsimp [c]; rw [sub_smul, one_smul, sub_sub_cancel]
    rw [hdiff, norm_smul, Real.norm_of_nonneg ha_div_nn]
    calc (a / (2 * τ)) * ‖x₀‖ ≤ (a / (2 * τ)) * τ :=
          mul_le_mul_of_nonneg_left hx₀_le ha_div_nn
      _ = a / 2 := by field_simp [hτ.ne']
  · intro y hy
    have hyc : ‖y - c‖ ≤ a / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, R_s] using hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by
      simpa using norm_add_le (y - c) c
    have hc_norm : ‖c‖ ≤ (1 - a / (2 * τ)) * τ := by
      dsimp [c]
      rw [norm_smul, Real.norm_of_nonneg hc_coeff_nn]
      exact mul_le_mul_of_nonneg_left hx₀_le hc_coeff_nn
    have hsum : a / 2 + (1 - a / (2 * τ)) * τ = τ := by
      field_simp [hτ.ne']; ring
    linarith
  · intro y hy w hw
    have hyc : ‖y - c‖ ≤ a / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, R_s] using hy
    have hwc : ‖w - c‖ ≤ a / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, R_s] using hw
    have htri : ‖w - y‖ ≤ ‖w - c‖ + ‖c - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - c) (c - y)
    rw [norm_sub_rev c y] at htri
    linarith

/-- Single-variable homothety `L¹`-to-`L²` bound on `B_* = Metric.closedBall c R_s` (`R_s > 0`):
for any `p₀ ∈ B_*`, `α ∈ (0, 1]`, and continuous `h : Vec3 → ℝ` on `B_*`,
`V_*⁻¹ ∫_{B_*} h((1 - α) p₀ + α u) du ≤ (√V_*)⁻¹ * √(∫_{B_*} h(z)² dz) / (α √α)`. -/
lemma closedBall_homothety_avg_le {c : Vec3} {R_s : ℝ} (hR_s : 0 < R_s)
    {p₀ : Vec3} (hp₀ : p₀ ∈ Metric.closedBall c R_s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {h : Vec3 → ℝ} (hh_cont : ContinuousOn h (Metric.closedBall c R_s)) :
    let B := Metric.closedBall c R_s
    let V := (volume : Measure Vec3).real B
    V⁻¹ * (∫ u in B, h ((1 - α) • p₀ + α • u)) ≤
      (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α) := by
  intro B V
  have hV_eq : V = R_s ^ 3 * unitClosedBallVol3 := closedBall_vol3_eq c hR_s.le
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos (pow_pos hR_s 3) unitClosedBallVol3_pos
  let T : Vec3 → Vec3 := fun u => (1 - α) • p₀ + α • u
  have hT_cont : Continuous T :=
    continuous_const.add ((continuous_const : Continuous fun _ : Vec3 => α).smul continuous_id)
  have hT_maps : MapsTo T B B := fun u hu =>
    convex_closedBall c R_s hp₀ hu (sub_nonneg.mpr hα1) hα0.le (by ring)
  have hhT_cont : ContinuousOn (fun u => h (T u)) B := hh_cont.comp hT_cont.continuousOn hT_maps
  have hcs := closedBall_l1_le_sqrt_vol_mul_l2 c hR_s.le hhT_cont
  have hT_fderiv : ∀ u ∈ B,
      HasFDerivWithinAt T (α • ContinuousLinearMap.id ℝ Vec3) B u := by
    intro u _
    have hd : HasFDerivAt (fun v : Vec3 => (1 - α) • p₀ + (α • ContinuousLinearMap.id ℝ Vec3) v)
        (α • ContinuousLinearMap.id ℝ Vec3) u :=
      ((α • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt).const_add ((1 - α) • p₀)
    exact hd.hasFDerivWithinAt
  have hT_inj : InjOn T B := by
    intro u₁ _ u₂ _ heq
    have h1 : α • u₁ = α • u₂ := add_left_cancel heq
    calc u₁ = α⁻¹ • (α • u₁) := (inv_smul_smul₀ hα0.ne' u₁).symm
      _ = α⁻¹ • (α • u₂) := by rw [h1]
      _ = u₂ := inv_smul_smul₀ hα0.ne' u₂
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure Vec3) measurableSet_closedBall hT_fderiv hT_inj (fun z => (h z) ^ 2)
  have hdet_eq : |((α • ContinuousLinearMap.id ℝ Vec3).det : ℝ)| = α ^ 3 := by
    have hd : ((α • ContinuousLinearMap.id ℝ Vec3).det : ℝ) = α ^ 3 := by
      change LinearMap.det (α • LinearMap.id : Vec3 →ₗ[ℝ] Vec3) = α ^ 3
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      simp [Vec3]
    rw [hd, abs_of_pos (pow_pos hα0 3)]
  simp only [hdet_eq, smul_eq_mul] at hjac
  rw [MeasureTheory.integral_const_mul] at hjac
  have himg_le : (∫ z in T '' B, (h z) ^ 2) ≤ ∫ z in B, (h z) ^ 2 := by
    refine setIntegral_mono_set ((hh_cont.pow 2).integrableOn_compact (isCompact_closedBall c R_s))
      (Eventually.of_forall fun z => sq_nonneg (h z))
      (Eventually.of_forall (image_subset_iff.mpr hT_maps))
  have hl2_sq_le : (∫ u in B, (h (T u)) ^ 2) ≤ (∫ z in B, (h z) ^ 2) / (α ^ 3) := by
    rw [le_div_iff₀ (pow_pos hα0 3), mul_comm]
    linarith [hjac, himg_le]
  have hl2_le : Real.sqrt (∫ u in B, (h (T u)) ^ 2) ≤
      Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α) := by
    have hsq_α : Real.sqrt (α ^ 3) = α * Real.sqrt α := by
      have h1 : α ^ 3 = α ^ 2 * α := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0.le]
    rw [← hsq_α, ← Real.sqrt_div (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hl2_sq_le
  have hm1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hV_pos.le)
  have hm2 : V⁻¹ * (Real.sqrt V * Real.sqrt (∫ u in B, (h (T u)) ^ 2)) ≤
      V⁻¹ * (Real.sqrt V * (Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl2_le (Real.sqrt_nonneg V)) (inv_nonneg.mpr hV_pos.le)
  have hV_simp : V⁻¹ * Real.sqrt V = (Real.sqrt V)⁻¹ := by
    have hrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    nth_rw 1 [← Real.sq_sqrt hV_pos.le]
    field_simp [hrt_pos.ne']
  calc V⁻¹ * (∫ u in B, h (T u))
      ≤ V⁻¹ * (Real.sqrt V * (Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α))) :=
        le_trans hm1 hm2
    _ = (V⁻¹ * Real.sqrt V) * (Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α)) := by ring
    _ = (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (h z) ^ 2) / (α * Real.sqrt α) := by
        rw [hV_simp]; ring

/-- Parametric continuity of `p ↦ ∫ z in Metric.closedBall c R_s, F (p, z)` for continuous `F`
on `K ×ˢ Metric.closedBall c R_s` with `K` compact (`[TopologicalSpace P] [FirstCountableTopology P]`). -/
lemma continuousOn_setIntegral_closedBall {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {K : Set P} (hK : IsCompact K) (c : Vec3) (R_s : ℝ)
    {F : P × Vec3 → ℝ} (hF : ContinuousOn F (K ×ˢ Metric.closedBall c R_s)) :
    ContinuousOn (fun p : P => ∫ z in Metric.closedBall c R_s, F (p, z)) K := by
  let B := Metric.closedBall c R_s
  have hB_cpt : IsCompact B := isCompact_closedBall c R_s
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_cpt.measure_lt_top⟩
  obtain ⟨M, hM⟩ := (hK.prod hB_cpt).exists_bound_of_continuousOn hF
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict B)
    (bound := fun _ : Vec3 => M) ?_ ?_ (integrable_const M) ?_
  · intro p hp
    have hc : ContinuousOn (fun z : Vec3 => F (p, z)) B :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hp, hz⟩)
    exact (hc.integrableOn_compact hB_cpt).aestronglyMeasurable
  · intro p hp
    exact ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => hM (p, z) ⟨hp, hz⟩
  · exact ae_restrict_of_forall_mem measurableSet_closedBall fun z hz =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun p hp => ⟨hp, hz⟩)

/-- Parametric continuity of `p ↦ ∫ u in a..b, F (p, u)` (`a ≤ b`) for continuous `F`
on `K ×ˢ Icc a b` with `K` compact (`[TopologicalSpace P] [FirstCountableTopology P]`). -/
lemma continuousOn_intervalIntegral_compact {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {K : Set P} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    {F : P × ℝ → ℝ} (hF : ContinuousOn F (K ×ˢ Icc a b)) :
    ContinuousOn (fun p : P => ∫ u in a..b, F (p, u)) K := by
  have hI_cpt : IsCompact (Icc a b) := isCompact_Icc
  have hIoc_lt : (volume : Measure ℝ) (Ioc a b) < ⊤ :=
    lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) hI_cpt.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hIoc_lt⟩
  obtain ⟨M, hM⟩ := (hK.prod hI_cpt).exists_bound_of_continuousOn hF
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Ioc a b))
    (bound := fun _ : ℝ => M) ?_ ?_ (integrable_const M) ?_
  · intro p hp
    have hc : ContinuousOn (fun u : ℝ => F (p, u)) (Icc a b) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hp, hu⟩)
    exact ((hc.integrableOn_compact hI_cpt).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  · intro p hp
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      hM (p, u) ⟨hp, Ioc_subset_Icc_self hu⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp, Ioc_subset_Icc_self hu⟩)

/-- **2-Step Double-Homothety Closed-Ball Average Bound**:
For any `B_* = Metric.closedBall c R_s` (`R_s > 0`), `x₀ ∈ B_*`, and continuous nonnegative
`G : Vec3 → ℝ` on `B_*`,
`V_*⁻² ∫₀¹ ∫₀¹ (∫_{B_*} ∫_{B_*} G((1 - φ)((1 - θ) x₀ + θ y) + φ w) dw dy) dφ dθ
  ≤ 12 * (√V_*)⁻¹ * √(∫_{B_*} G(z)² dz)`. -/
lemma double_homothety_closedBall_avg_le {c : Vec3} {R_s : ℝ} (hR_s : 0 < R_s)
    {x₀ : Vec3} (hx₀ : x₀ ∈ Metric.closedBall c R_s)
    {G : Vec3 → ℝ} (hG_cont : ContinuousOn G (Metric.closedBall c R_s))
    (_hG_nn : ∀ z ∈ Metric.closedBall c R_s, 0 ≤ G z) :
    let B := Metric.closedBall c R_s
    let V := (volume : Measure Vec3).real B
    V⁻¹ ^ 2 * (∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1,
        (∫ y in B, ∫ w in B, G ((1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w))) ≤
      12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G z) ^ 2) := by
  intro B V
  have hB_cpt : IsCompact B := isCompact_closedBall c R_s
  have hI01_cpt : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hV_eq : V = R_s ^ 3 * unitClosedBallVol3 := closedBall_vol3_eq c hR_s.le
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos (pow_pos hR_s 3) unitClosedBallVol3_pos
  let L2_G : ℝ := Real.sqrt (∫ z in B, (G z) ^ 2)
  have hL2_nn : 0 ≤ L2_G := Real.sqrt_nonneg _
  obtain ⟨pt, hpt_def⟩ : ∃ fn : ℝ → ℝ → Vec3 → Vec3 → Vec3,
      fn = fun θ φ y w => (1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w := ⟨_, rfl⟩
  have hpt_mem : ∀ {θ φ : ℝ} {y w : Vec3},
      θ ∈ Icc (0 : ℝ) 1 → φ ∈ Icc (0 : ℝ) 1 → y ∈ B → w ∈ B → pt θ φ y w ∈ B := by
    intro θ φ y w hθ hφ hy hw
    rw [hpt_def]
    have hz₁ : (1 - θ) • x₀ + θ • y ∈ B :=
      convex_closedBall c R_s hx₀ hy (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    exact convex_closedBall c R_s hz₁ hw (sub_nonneg.mpr hφ.2) hφ.1 (by ring)
  obtain ⟨I_inner, hIi_def⟩ : ∃ fn : (ℝ × ℝ) × Vec3 → ℝ,
      fn = fun q => ∫ w in B, G (pt q.1.1 q.1.2 q.2 w) := ⟨_, rfl⟩
  have hI_inner_c : ContinuousOn I_inner
      (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B)) := by
    rw [hIi_def]
    refine continuousOn_setIntegral_closedBall (P := (ℝ × ℝ) × Vec3)
      (F := G ∘ fun r : ((ℝ × ℝ) × Vec3) × Vec3 => pt r.1.1.1 r.1.1.2 r.1.2 r.2)
      ((hI01_cpt.prod hI01_cpt).prod hB_cpt) c R_s ?_
    have hpt_c : Continuous (fun r : ((ℝ × ℝ) × Vec3) × Vec3 =>
        pt r.1.1.1 r.1.1.2 r.1.2 r.2) := by
      simp_rw [hpt_def]
      have hcθ : Continuous (fun r : ((ℝ × ℝ) × Vec3) × Vec3 => r.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_fst)
      have hcφ : Continuous (fun r : ((ℝ × ℝ) × Vec3) × Vec3 => r.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp continuous_fst)
      have hcy : Continuous (fun r : ((ℝ × ℝ) × Vec3) × Vec3 => r.1.2) :=
        continuous_snd.comp continuous_fst
      have hcw : Continuous (fun r : ((ℝ × ℝ) × Vec3) × Vec3 => r.2) :=
        continuous_snd
      exact ((continuous_const.sub hcφ).smul
        (((continuous_const.sub hcθ).smul continuous_const).add (hcθ.smul hcy))).add
        (hcφ.smul hcw)
    exact hG_cont.comp hpt_c.continuousOn fun r hr => hpt_mem hr.1.1.1 hr.1.1.2 hr.1.2 hr.2
  obtain ⟨I_outer, hIo_def⟩ : ∃ fn : ℝ × ℝ → ℝ,
      fn = fun p => ∫ y in B, I_inner (p, y) := ⟨_, rfl⟩
  have hI_outer_c : ContinuousOn I_outer (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [hIo_def]
    exact continuousOn_setIntegral_closedBall (P := ℝ × ℝ) (F := I_inner)
      (hI01_cpt.prod hI01_cpt) c R_s hI_inner_c
  let J : ℝ → ℝ → ℝ := fun θ φ => V⁻¹ ^ 2 * I_outer (θ, φ)
  have hJ_c : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hI_outer_c
  obtain ⟨M₀, hM₀⟩ := hB_cpt.exists_bound_of_continuousOn hG_cont
  let M_G : ℝ := max M₀ 0
  have hMG_nn : 0 ≤ M_G := le_max_right M₀ 0
  have hG_le_M : ∀ z ∈ B, G z ≤ M_G := fun z hz =>
    le_trans (le_abs_self _)
      (le_trans (by simpa [Real.norm_eq_abs] using hM₀ z hz) (le_max_left M₀ 0))
  have hJ_le_M : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) 1, J θ φ ≤ M_G := by
    intro θ hθ φ hφ
    have hinner_le : ∀ y ∈ B, I_inner ((θ, φ), y) ≤ V * M_G := by
      intro y hy
      have hc_w : ContinuousOn (G ∘ fun w => pt θ φ y w) B := by
        have hc_ptw : Continuous (fun w : Vec3 => pt θ φ y w) := by
          simp_rw [hpt_def]
          exact continuous_const.add
            ((continuous_const : Continuous fun _ : Vec3 => φ).smul continuous_id)
        exact hG_cont.comp hc_ptw.continuousOn (fun w hw => hpt_mem hθ hφ hy hw)
      have hm := setIntegral_mono_on (μ := volume) (g := fun _ : Vec3 => M_G)
        (hc_w.integrableOn_compact hB_cpt)
        (continuousOn_const.integrableOn_compact hB_cpt) measurableSet_closedBall
        (fun w hw => hG_le_M _ (hpt_mem hθ hφ hy hw))
      rw [hIi_def]; simpa [V, smul_eq_mul, mul_comm] using hm
    have hc_y : ContinuousOn (fun y => I_inner ((θ, φ), y)) B :=
      hI_inner_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨⟨hθ, hφ⟩, hy⟩)
    have hm_y := setIntegral_mono_on (μ := volume) (g := fun _ : Vec3 => V * M_G)
      (hc_y.integrableOn_compact hB_cpt)
      (continuousOn_const.integrableOn_compact hB_cpt) measurableSet_closedBall hinner_le
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul] at hm_y
    dsimp [J]; rw [hIo_def]
    have hm2 := mul_le_mul_of_nonneg_left hm_y (sq_nonneg V⁻¹)
    have hsim : V⁻¹ ^ 2 * (V * (V * M_G)) = M_G := by field_simp [hV_pos.ne']
    rwa [hsim] at hm2
  -- Key interior bound: for `θ ∈ (0, 1)`, `∫ φ in 0..1, J θ φ ≤ 6 * (√V)⁻¹ * L2_G / √θ`.
  have hJ_phi_int_le : ∀ θ : ℝ, 0 < θ → θ < 1 →
      (∫ φ in (0 : ℝ)..1, J θ φ) ≤ 6 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ := by
    intro θ hθ0 hθ1
    have hθ_cc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
    have hJθ_c : ContinuousOn (J θ) (Icc (0 : ℝ) 1) :=
      hJ_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hθ_cc, hφ⟩)
    have hθ2_pos : 0 < θ / 2 := half_pos hθ0
    have hθ2_le1 : θ / 2 ≤ 1 := by linarith
    have hi_left : IntervalIntegrable (J θ) volume 0 (θ / 2) :=
      (hJθ_c.mono (by rw [Set.uIcc_of_le hθ2_pos.le]; exact fun φ hφ => ⟨hφ.1, le_trans hφ.2 hθ2_le1⟩)).intervalIntegrable
    have hi_right : IntervalIntegrable (J θ) volume (θ / 2) 1 :=
      (hJθ_c.mono (by rw [Set.uIcc_of_le hθ2_le1]; exact fun φ hφ => ⟨le_trans hθ2_pos.le hφ.1, hφ.2⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    -- Branch B (`φ ∈ [0, θ / 2]`): Fubini swap + homothety in `y` with scale `α = (1 - φ) * θ ≥ θ / 2`.
    have hbranch_B : ∀ φ ∈ Icc (0 : ℝ) (θ / 2),
        J θ φ ≤ (Real.sqrt V)⁻¹ * L2_G / ((θ / 2) * Real.sqrt (θ / 2)) := by
      intro φ hφ
      have hφ_cc : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1, le_trans hφ.2 hθ2_le1⟩
      have hφ_0 : 0 ≤ φ := hφ.1
      have hφ_hi : φ ≤ θ / 2 := hφ.2
      have hφ_half : φ ≤ 1 / 2 := by linarith
      let α : ℝ := (1 - φ) * θ
      have hα_ge : θ / 2 ≤ α := by
        dsimp [α]
        have hm := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - φ) hθ0.le
        linarith
      have hα_pos : 0 < α := lt_of_lt_of_le hθ2_pos hα_ge
      have h1_sub_α_pos : 0 < 1 - α := by
        dsimp [α]
        have h1 : (1 - φ) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0.le
        linarith
      have hα_le1 : α ≤ 1 := by linarith
      have hpair_c : ContinuousOn (G ∘ fun z : Vec3 × Vec3 => pt θ φ z.1 z.2) (B ×ˢ B) := by
        have hpt2_c : Continuous (fun z : Vec3 × Vec3 => pt θ φ z.1 z.2) := by
          simp_rw [hpt_def]
          exact (((continuous_const : Continuous fun _ : Vec3 × Vec3 => 1 - φ).smul
            (continuous_const.add
              ((continuous_const : Continuous fun _ : Vec3 × Vec3 => θ).smul continuous_fst))).add
            ((continuous_const : Continuous fun _ : Vec3 × Vec3 => φ).smul continuous_snd))
        exact hG_cont.comp hpt2_c.continuousOn fun z hz => hpt_mem hθ_cc hφ_cc hz.1 hz.2
      have hint_prod : Integrable (Function.uncurry fun y w => G (pt θ φ y w))
          ((volume.restrict B).prod (volume.restrict B)) := by
        rw [Measure.prod_restrict]
        exact hpair_c.integrableOn_compact (hB_cpt.prod hB_cpt)
      have hswap := MeasureTheory.integral_integral_swap hint_prod
      have hJ_swap : J θ φ = V⁻¹ * ∫ w in B, (V⁻¹ * ∫ y in B, G (pt θ φ y w)) := by
        dsimp [J]; rw [hIo_def]; simp_rw [hIi_def]
        rw [hswap]
        calc V⁻¹ ^ 2 * (∫ w in B, ∫ y in B, G (pt θ φ y w))
            = V⁻¹ * (V⁻¹ * ∫ w in B, ∫ y in B, G (pt θ φ y w)) := by ring
          _ = V⁻¹ * ∫ w in B, (V⁻¹ * ∫ y in B, G (pt θ φ y w)) := by
              rw [MeasureTheory.integral_const_mul]
      rw [hJ_swap]
      have hhom_y : ∀ w ∈ B,
          V⁻¹ * (∫ y in B, G (pt θ φ y w)) ≤
            (Real.sqrt V)⁻¹ * L2_G / ((θ / 2) * Real.sqrt (θ / 2)) := by
        intro w hw
        let p₀ : Vec3 := (((1 - φ) * (1 - θ)) / (1 - α)) • x₀ + (φ / (1 - α)) • w
        have h1α_ne : 1 - α ≠ 0 := h1_sub_α_pos.ne'
        have hp₀_mem : p₀ ∈ B := by
          refine convex_closedBall c R_s hx₀ hw ?_ ?_ ?_
          · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h1_sub_α_pos.le
          · exact div_nonneg hφ_0 h1_sub_α_pos.le
          · rw [← add_div, div_eq_one_iff_eq h1α_ne]
            dsimp [α]; ring
        have hpt_eq : ∀ y : Vec3, pt θ φ y w = (1 - α) • p₀ + α • y := by
          intro y
          ext i
          have h1c : (1 - α) * (((1 - φ) * (1 - θ)) / (1 - α)) = (1 - φ) * (1 - θ) :=
            mul_div_cancel₀ _ h1α_ne
          have h2c : (1 - α) * (φ / (1 - α)) = φ := mul_div_cancel₀ _ h1α_ne
          rw [hpt_def]; dsimp only [p₀]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc (1 - φ) * ((1 - θ) * x₀ i + θ * y i) + φ * w i
              = ((1 - φ) * (1 - θ)) * x₀ i + φ * w i + ((1 - φ) * θ) * y i := by ring
            _ = ((1 - α) * (((1 - φ) * (1 - θ)) / (1 - α))) * x₀ i +
                  ((1 - α) * (φ / (1 - α))) * w i + α * y i := by
                  rw [h1c, h2c]
            _ = (1 - α) * (((1 - φ) * (1 - θ)) / (1 - α) * x₀ i + φ / (1 - α) * w i) + α * y i := by
                  ring
        simp_rw [hpt_eq]
        have hh1 := closedBall_homothety_avg_le hR_s hp₀_mem hα_pos hα_le1 hG_cont
        have hden_le : (θ / 2) * Real.sqrt (θ / 2) ≤ α * Real.sqrt α :=
          mul_le_mul hα_ge (Real.sqrt_le_sqrt hα_ge) (Real.sqrt_nonneg _) hα_pos.le
        exact le_trans hh1 (div_le_div_of_nonneg_left
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hL2_nn)
          (mul_pos hθ2_pos (Real.sqrt_pos.mpr hθ2_pos)) hden_le)
      have hc_w_int : ContinuousOn (fun w => V⁻¹ * ∫ y in B, G (pt θ φ y w)) B := by
        refine continuousOn_const.mul (continuousOn_setIntegral_closedBall (P := Vec3)
          (F := (G ∘ fun z : Vec3 × Vec3 => pt θ φ z.1 z.2) ∘ Prod.swap) hB_cpt c R_s ?_)
        exact hpair_c.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
      have hm_w := setIntegral_mono_on (μ := volume)
        (g := fun _ : Vec3 => (Real.sqrt V)⁻¹ * L2_G / ((θ / 2) * Real.sqrt (θ / 2)))
        (hc_w_int.integrableOn_compact hB_cpt)
        (continuousOn_const.integrableOn_compact hB_cpt) measurableSet_closedBall hhom_y
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul] at hm_w
      have hm2 := mul_le_mul_of_nonneg_left hm_w (inv_nonneg.mpr hV_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hm2
    have hint_B_le : (∫ φ in (0 : ℝ)..(θ / 2), J θ φ) ≤
        2 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ := by
      have hm := intervalIntegral.integral_mono_on hθ2_pos.le hi_left
        (continuous_const.intervalIntegrable (μ := volume) 0 (θ / 2)) hbranch_B
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      have hsim : (θ / 2) * ((Real.sqrt V)⁻¹ * L2_G / ((θ / 2) * Real.sqrt (θ / 2))) =
          Real.sqrt 2 * ((Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ) := by
        have hrt_div : Real.sqrt (θ / 2) = Real.sqrt θ / Real.sqrt 2 :=
          Real.sqrt_div hθ0.le 2
        have hrtθ_ne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
        have hrt2_ne : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [hrt_div]
        field_simp [hθ0.ne', hrtθ_ne, hrt2_ne]
      rw [hsim] at hm
      have hrt2_le : Real.sqrt (2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hfac_nn : 0 ≤ (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hL2_nn) (Real.sqrt_nonneg _)
      calc (∫ φ in (0 : ℝ)..(θ / 2), J θ φ)
          ≤ Real.sqrt 2 * ((Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ) := hm
        _ ≤ 2 * ((Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ) :=
            mul_le_mul_of_nonneg_right hrt2_le hfac_nn
        _ = 2 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ := by ring
    -- Branch A (`φ ∈ [θ / 2, 1]`): homothety in `w` with scale `α = φ`.
    have hbranch_A : ∀ φ ∈ Icc (θ / 2) 1,
        J θ φ ≤ ((Real.sqrt V)⁻¹ * L2_G) * (1 / (φ * Real.sqrt φ)) := by
      intro φ hφ
      have hφ_pos : 0 < φ := lt_of_lt_of_le hθ2_pos hφ.1
      have hhom_w : ∀ y ∈ B,
          V⁻¹ * I_inner ((θ, φ), y) ≤ (Real.sqrt V)⁻¹ * L2_G / (φ * Real.sqrt φ) := by
        intro y hy
        rw [hIi_def]
        dsimp only []
        simp_rw [hpt_def]
        have hz₁ : (1 - θ) • x₀ + θ • y ∈ B :=
          convex_closedBall c R_s hx₀ hy (sub_nonneg.mpr hθ1.le) hθ0.le (by ring)
        exact closedBall_homothety_avg_le hR_s hz₁ hφ_pos hφ.2 hG_cont
      have hc_y : ContinuousOn (fun y => V⁻¹ * I_inner ((θ, φ), y)) B :=
        continuousOn_const.mul (hI_inner_c.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨⟨hθ_cc, ⟨hφ_pos.le, hφ.2⟩⟩, hy⟩))
      have hm_y := setIntegral_mono_on (μ := volume)
        (g := fun _ : Vec3 => (Real.sqrt V)⁻¹ * L2_G / (φ * Real.sqrt φ))
        (hc_y.integrableOn_compact hB_cpt)
        (continuousOn_const.integrableOn_compact hB_cpt) measurableSet_closedBall hhom_w
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul] at hm_y
      dsimp [J]; rw [hIo_def]
      have hpull : V⁻¹ ^ 2 * (∫ y in B, I_inner ((θ, φ), y)) =
          V⁻¹ * ∫ y in B, (V⁻¹ * I_inner ((θ, φ), y)) := by
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hpull]
      have hm2 := mul_le_mul_of_nonneg_left hm_y (inv_nonneg.mpr hV_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hm2
      linarith [show (Real.sqrt V)⁻¹ * L2_G / (φ * Real.sqrt φ) =
        ((Real.sqrt V)⁻¹ * L2_G) * (1 / (φ * Real.sqrt φ)) by ring]
    have hker_c : ContinuousOn (fun φ : ℝ => 1 / (φ * Real.sqrt φ)) (Icc (θ / 2) 1) := by
      refine continuousOn_const.div (continuousOn_id.mul continuousOn_id.sqrt) ?_
      intro φ hφ
      have hφ_pos : 0 < φ := lt_of_lt_of_le hθ2_pos hφ.1
      exact (mul_pos hφ_pos (Real.sqrt_pos.mpr hφ_pos)).ne'
    have hker_int : (∫ φ in (θ / 2)..1, (1 / (φ * Real.sqrt φ))) =
        (-2 / Real.sqrt 1) - (-2 / Real.sqrt (θ / 2)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => -2 / Real.sqrt φ)
        (fun φ hφ => ?_) ((hker_c.mono (by rw [Set.uIcc_of_le hθ2_le1])).intervalIntegrable)
      rw [Set.uIcc_of_le hθ2_le1] at hφ
      have hφ_pos : 0 < φ := lt_of_lt_of_le hθ2_pos hφ.1
      have hrt_pos : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ_pos
      have hd : HasDerivAt (fun u : ℝ => (-2 : ℝ) * (Real.sqrt u)⁻¹)
          ((-2 : ℝ) * (-(1 / (2 * Real.sqrt φ)) / (Real.sqrt φ) ^ 2)) φ :=
        ((Real.hasDerivAt_sqrt hφ_pos.ne').inv hrt_pos.ne').const_mul (-2 : ℝ)
      have hfn_eq : (fun u : ℝ => (-2 : ℝ) / Real.sqrt u) =
          (fun u : ℝ => (-2 : ℝ) * (Real.sqrt u)⁻¹) := by ext u; rw [div_eq_mul_inv]
      rw [hfn_eq]
      convert hd using 1
      have hsq : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt hφ_pos.le
      rw [hsq]
      field_simp [hφ_pos.ne', hrt_pos.ne']
    have hker_le : (∫ φ in (θ / 2)..1, (1 / (φ * Real.sqrt φ))) ≤ 4 / Real.sqrt θ := by
      rw [hker_int, Real.sqrt_one, Real.sqrt_div hθ0.le 2]
      have hrtθ_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
      have hrt2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hrt2_le : Real.sqrt (2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hrew : (-2 : ℝ) / 1 - (-2) / (Real.sqrt θ / Real.sqrt 2) =
          -2 + (2 * Real.sqrt 2) / Real.sqrt θ := by
        field_simp [hrtθ_pos.ne', hrt2_pos.ne']; ring
      rw [hrew]
      have hm : (2 * Real.sqrt 2) / Real.sqrt θ ≤ 4 / Real.sqrt θ :=
        div_le_div_of_nonneg_right (by linarith) hrtθ_pos.le
      linarith
    have hint_A_le : (∫ φ in (θ / 2)..1, J θ φ) ≤
        4 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ := by
      have hi_ker : IntervalIntegrable
          (fun φ => ((Real.sqrt V)⁻¹ * L2_G) * (1 / (φ * Real.sqrt φ))) volume (θ / 2) 1 :=
        ((continuousOn_const.mul hker_c).mono (by rw [Set.uIcc_of_le hθ2_le1])).intervalIntegrable
      have hm : (∫ φ in (θ / 2)..1, J θ φ) ≤
          ((Real.sqrt V)⁻¹ * L2_G) * ∫ φ in (θ / 2)..1, (1 / (φ * Real.sqrt φ)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hθ2_le1 hi_right hi_ker hbranch_A
      have hm2 := mul_le_mul_of_nonneg_left hker_le
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg V)) hL2_nn)
      calc (∫ φ in (θ / 2)..1, J θ φ)
          ≤ ((Real.sqrt V)⁻¹ * L2_G) * (4 / Real.sqrt θ) := le_trans hm hm2
        _ = 4 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ := by ring
    linarith [hint_B_le, hint_A_le,
      show 2 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ + 4 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ =
        6 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ by ring]
  -- Integrate `θ ↦ ∫ φ in 0..1, J θ φ` over `[0, η] ∪ [η, 1 - η] ∪ [1 - η, 1]` and send `η ↓ 0`.
  let K_θ : ℝ → ℝ := fun θ => ∫ φ in (0 : ℝ)..1, J θ φ
  have hK_c : ContinuousOn K_θ (Icc (0 : ℝ) 1) :=
    continuousOn_intervalIntegral_compact (P := ℝ) (F := fun p : ℝ × ℝ => J p.1 p.2)
      hI01_cpt zero_le_one hJ_c
  have hK_le_M : ∀ θ ∈ Icc (0 : ℝ) 1, K_θ θ ≤ M_G := by
    intro θ hθ
    have hJθ_c : ContinuousOn (J θ) (Icc (0 : ℝ) 1) :=
      hJ_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hθ, hφ⟩)
    have hm := intervalIntegral.integral_mono_on zero_le_one
      ((hJθ_c.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      (continuous_const.intervalIntegrable (μ := volume) 0 1) (hJ_le_M θ hθ)
    simpa [K_θ, intervalIntegral.integral_const, smul_eq_mul] using hm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := min (1 / 4 : ℝ) (ε / (2 * (M_G + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le_q : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_eps : η ≤ ε / (2 * (M_G + 1)) := min_le_right _ _
  have h1_sub_η : η ≤ 1 - η := by linarith
  have hKi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable K_θ volume a b := by
    intro a b ha hab hb
    refine (hK_c.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact fun u hu => ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
  have hsplit : (∫ θ in (0 : ℝ)..1, K_θ θ) =
      ((∫ θ in (0 : ℝ)..η, K_θ θ) + (∫ θ in η..(1 - η), K_θ θ)) +
        (∫ θ in (1 - η)..1, K_θ θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hKi 0 η le_rfl hη_pos.le (by linarith))
          (hKi η (1 - η) hη_pos.le h1_sub_η (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (hKi 0 (1 - η) le_rfl (by linarith) (by linarith))
          (hKi (1 - η) 1 (by linarith) (by linarith) le_rfl)]
  have hcap_l : (∫ θ in (0 : ℝ)..η, K_θ θ) ≤ η * M_G := by
    have hm := intervalIntegral.integral_mono_on hη_pos.le
      (hKi 0 η le_rfl hη_pos.le (by linarith)) (continuous_const.intervalIntegrable (μ := volume) 0 η)
      fun θ hθ => hK_le_M θ ⟨hθ.1, by linarith [hθ.2]⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hcap_r : (∫ θ in (1 - η)..1, K_θ θ) ≤ η * M_G := by
    have hm := intervalIntegral.integral_mono_on (by linarith : 1 - η ≤ 1)
      (hKi (1 - η) 1 (by linarith) (by linarith) le_rfl)
      (continuous_const.intervalIntegrable (μ := volume) (1 - η) 1)
      fun θ hθ => hK_le_M θ ⟨by linarith [hθ.1], hθ.2⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hmid : (∫ θ in η..(1 - η), K_θ θ) ≤ 12 * (Real.sqrt V)⁻¹ * L2_G := by
    have hinv_c : ContinuousOn (fun θ : ℝ => 1 / Real.sqrt θ) (Icc η (1 - η)) := by
      refine continuousOn_const.div continuousOn_id.sqrt fun θ hθ => ?_
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hη_pos hθ.1)).ne'
    have hi_rhs : IntervalIntegrable
        (fun θ => (6 * (Real.sqrt V)⁻¹ * L2_G) * (1 / Real.sqrt θ)) volume η (1 - η) :=
      ((continuousOn_const.mul hinv_c).mono (by rw [Set.uIcc_of_le h1_sub_η])).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on h1_sub_η
      (hKi η (1 - η) hη_pos.le h1_sub_η (by linarith)) hi_rhs fun θ hθ => by
        have h1 := hJ_phi_int_le θ (lt_of_lt_of_le hη_pos hθ.1) (by linarith [hθ.2])
        linarith [show 6 * (Real.sqrt V)⁻¹ * L2_G / Real.sqrt θ =
          (6 * (Real.sqrt V)⁻¹ * L2_G) * (1 / Real.sqrt θ) by ring]
    rw [intervalIntegral.integral_const_mul] at hm
    have hftc : (∫ θ in η..(1 - η), (1 / Real.sqrt θ)) =
        2 * Real.sqrt (1 - η) - 2 * Real.sqrt η := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => 2 * Real.sqrt θ)
        (fun θ hθ => ?_) ((hinv_c.mono (by rw [Set.uIcc_of_le h1_sub_η])).intervalIntegrable)
      rw [Set.uIcc_of_le h1_sub_η] at hθ
      have hθ_pos : 0 < θ := lt_of_lt_of_le hη_pos hθ.1
      have hd := (Real.hasDerivAt_sqrt hθ_pos.ne').const_mul (2 : ℝ)
      convert hd using 1
      field_simp [(Real.sqrt_pos.mpr hθ_pos).ne']
    have hint_sqrt_le : (∫ θ in η..(1 - η), (1 / Real.sqrt θ)) ≤ 2 := by
      rw [hftc]
      have h1 : Real.sqrt (1 - η) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h2 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
      linarith
    have hm2 := mul_le_mul_of_nonneg_left hint_sqrt_le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (inv_nonneg.mpr (Real.sqrt_nonneg V))) hL2_nn)
    linarith [hm, hm2,
      show (6 * (Real.sqrt V)⁻¹ * L2_G) * 2 = 12 * (Real.sqrt V)⁻¹ * L2_G by ring]
  have h2η_le : 2 * (η * M_G) ≤ ε := by
    calc 2 * (η * M_G) ≤ 2 * ((ε / (2 * (M_G + 1))) * (M_G + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hη_le_eps (by linarith) hMG_nn (div_nonneg hε.le (by positivity))
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < M_G + 1).ne']
  have hpull : V⁻¹ ^ 2 * (∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1, I_outer (θ, φ)) =
      ∫ θ in (0 : ℝ)..1, K_θ θ := by
    dsimp [K_θ, J]
    simp_rw [intervalIntegral.integral_const_mul]
  simp_rw [hIo_def, hIi_def, hpt_def] at hpull
  rw [hpull, hsplit]
  linarith

/-- Abstract 2-step segment averaging + double-homothety bound on `B = Metric.closedBall c R_s`
(`R_s > 0`, `K ≥ 0`, `x₀ ∈ B`), separating ball Fubini/continuity from 4D geometric definitions. -/
lemma two_step_segment_closedBall_avg_le {c : Vec3} {R_s K : ℝ}
    (hR_s : 0 < R_s) (hK : 0 ≤ K) {x₀ : Vec3} (hx₀ : x₀ ∈ Metric.closedBall c R_s)
    {f₀ g G : Vec3 → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Metric.closedBall c R_s))
    (hg_cont : ContinuousOn g (Metric.closedBall c R_s))
    (hG_cont : ContinuousOn G (Metric.closedBall c R_s))
    (hG_nn : ∀ z ∈ Metric.closedBall c R_s, 0 ≤ G z)
    (hstep1 : ∀ y ∈ Metric.closedBall c R_s,
      f₀ x₀ ≤ f₀ y + K * ∫ θ in (0 : ℝ)..1, g ((1 - θ) • x₀ + θ • y))
    (hstep2 : ∀ z₁ ∈ Metric.closedBall c R_s, ∀ w ∈ Metric.closedBall c R_s,
      g z₁ ≤ g w + K * ∫ φ in (0 : ℝ)..1, G ((1 - φ) • z₁ + φ • w)) :
    let B := Metric.closedBall c R_s
    let V := (volume : Measure Vec3).real B
    f₀ x₀ ≤ V⁻¹ * (∫ y in B, f₀ y) +
      K * (V⁻¹ * ∫ w in B, g w) +
      K ^ 2 * (12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G z) ^ 2)) := by
  intro B V
  have hB_cpt : IsCompact B := isCompact_closedBall c R_s
  have hI01_cpt : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hV_pos : 0 < V := by
    dsimp only [V, B]
    rw [closedBall_vol3_eq c hR_s.le]
    exact mul_pos (pow_pos hR_s 3) unitClosedBallVol3_pos
  have hstep2_avg : ∀ z₁ ∈ B,
      g z₁ ≤ V⁻¹ * (∫ w in B, g w) +
        K * V⁻¹ * ∫ φ in (0 : ℝ)..1, ∫ w in B, G ((1 - φ) • z₁ + φ • w) := by
    intro z₁ hz₁
    let K_w : Vec3 → ℝ := fun w => ∫ φ in (0 : ℝ)..1, G ((1 - φ) • z₁ + φ • w)
    have hG_prod_c : ContinuousOn (G ∘ fun p : Vec3 × ℝ => (1 - p.2) • z₁ + p.2 • p.1)
        (B ×ˢ Icc (0 : ℝ) 1) := by
      have hc_map : Continuous (fun p : Vec3 × ℝ => (1 - p.2) • z₁ + p.2 • p.1) :=
        ((continuous_const.sub continuous_snd).smul continuous_const).add
          (continuous_snd.smul continuous_fst)
      exact hG_cont.comp hc_map.continuousOn fun p hp =>
        convex_closedBall c R_s hz₁ hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
    have hKw_c : ContinuousOn K_w B :=
      continuousOn_intervalIntegral_compact (P := Vec3)
        (F := G ∘ fun p : Vec3 × ℝ => (1 - p.2) • z₁ + p.2 • p.1)
        hB_cpt zero_le_one hG_prod_c
    have hi_g : IntegrableOn g B volume := hg_cont.integrableOn_compact hB_cpt
    have hi_K : IntegrableOn K_w B volume := hKw_c.integrableOn_compact hB_cpt
    have hm := setIntegral_mono_on (μ := volume) (f := fun _ : Vec3 => g z₁)
      (g := fun w : Vec3 => g w + K * K_w w)
      (continuousOn_const.integrableOn_compact hB_cpt)
      (hi_g.add (hi_K.const_mul K)) measurableSet_closedBall (hstep2 z₁ hz₁)
    have hadd_eq : (∫ x in B, (g x + K * K_w x)) =
        (∫ x in B, g x) + ∫ x in B, K * K_w x :=
      MeasureTheory.integral_add (μ := volume.restrict B) hi_g (hi_K.const_mul K)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hadd_eq,
        MeasureTheory.integral_const_mul] at hm
    have hint_prod : Integrable (Function.uncurry fun w φ => G ((1 - φ) • z₁ + φ • w))
        ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hG_prod_c.integrableOn_compact (hB_cpt.prod hI01_cpt)).mono_set
        (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    have hswap : (∫ w in B, K_w w) =
        ∫ φ in (0 : ℝ)..1, ∫ w in B, G ((1 - φ) • z₁ + φ • w) := by
      dsimp [K_w]
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap hint_prod
    rw [hswap] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hV_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hm2
    linarith [hm2,
      show V⁻¹ * ((∫ w in B, g w) + K * ∫ φ in (0 : ℝ)..1, ∫ w in B, G ((1 - φ) • z₁ + φ • w)) =
        V⁻¹ * (∫ w in B, g w) +
          K * V⁻¹ * ∫ φ in (0 : ℝ)..1, ∫ w in B, G ((1 - φ) • z₁ + φ • w) by ring]
  obtain ⟨pt4_fn, hpt4_def⟩ : ∃ fn : ℝ → ℝ → Vec3 → Vec3 → Vec3,
      fn = fun θ φ y w => (1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w := ⟨_, rfl⟩
  obtain ⟨I_w_fn, hIw_def⟩ : ∃ fn : (Vec3 × ℝ) × ℝ → ℝ,
      fn = fun q => ∫ w in B, G (pt4_fn q.1.2 q.2 q.1.1 w) := ⟨_, rfl⟩
  have hIw_c : ContinuousOn I_w_fn (((B ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) := by
    rw [hIw_def]
    refine continuousOn_setIntegral_closedBall (P := (Vec3 × ℝ) × ℝ)
      (F := G ∘ fun r : ((Vec3 × ℝ) × ℝ) × Vec3 => pt4_fn r.1.1.2 r.1.2 r.1.1.1 r.2)
      ((hB_cpt.prod hI01_cpt).prod hI01_cpt) c R_s ?_
    have hc_map : Continuous (fun r : ((Vec3 × ℝ) × ℝ) × Vec3 =>
        pt4_fn r.1.1.2 r.1.2 r.1.1.1 r.2) := by
      simp_rw [hpt4_def]
      have hcy : Continuous (fun r : ((Vec3 × ℝ) × ℝ) × Vec3 => r.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_fst)
      have hcθ : Continuous (fun r : ((Vec3 × ℝ) × ℝ) × Vec3 => r.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp continuous_fst)
      have hcφ : Continuous (fun r : ((Vec3 × ℝ) × ℝ) × Vec3 => r.1.2) :=
        continuous_snd.comp continuous_fst
      have hcw : Continuous (fun r : ((Vec3 × ℝ) × ℝ) × Vec3 => r.2) := continuous_snd
      exact ((continuous_const.sub hcφ).smul
        (((continuous_const.sub hcθ).smul continuous_const).add (hcθ.smul hcy))).add
        (hcφ.smul hcw)
    exact hG_cont.comp hc_map.continuousOn fun r hr => by
      rw [hpt4_def]
      have hz₁ := convex_closedBall c R_s hx₀ hr.1.1.1 (sub_nonneg.mpr hr.1.1.2.2) hr.1.1.2.1 (by ring)
      exact convex_closedBall c R_s hz₁ hr.2 (sub_nonneg.mpr hr.1.2.2) hr.1.2.1 (by ring)
  obtain ⟨I_φ_fn, hIφ_def⟩ : ∃ fn : Vec3 × ℝ → ℝ,
      fn = fun p => ∫ φ in (0 : ℝ)..1, I_w_fn (p, φ) := ⟨_, rfl⟩
  have hIφ_c : ContinuousOn I_φ_fn (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [hIφ_def]
    exact continuousOn_intervalIntegral_compact (P := Vec3 × ℝ) (F := I_w_fn)
      (hB_cpt.prod hI01_cpt) zero_le_one hIw_c
  obtain ⟨I_θ_fn, hIθ_def⟩ : ∃ fn : Vec3 → ℝ,
      fn = fun y => ∫ θ in (0 : ℝ)..1, I_φ_fn (y, θ) := ⟨_, rfl⟩
  have hIθ_c : ContinuousOn I_θ_fn B := by
    rw [hIθ_def]
    exact continuousOn_intervalIntegral_compact (P := Vec3) (F := I_φ_fn)
      hB_cpt zero_le_one hIφ_c
  let C_mid : ℝ := K * (V⁻¹ * ∫ w in B, g w)
  have hstep12_y : ∀ y ∈ B,
      f₀ x₀ ≤ (f₀ y + C_mid) + (K ^ 2 * V⁻¹) * I_θ_fn y := by
    intro y hy
    have hs1 := hstep1 y hy
    have hseg_c : Continuous (fun θ : ℝ => (1 - θ) • x₀ + θ • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_m : ∀ θ ∈ Icc (0 : ℝ) 1, (1 - θ) • x₀ + θ • y ∈ B := fun θ hθ =>
      convex_closedBall c R_s hx₀ hy (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hi_lhs : IntervalIntegrable (g ∘ fun θ => (1 - θ) • x₀ + θ • y) volume 0 1 :=
      ((hg_cont.comp hseg_c.continuousOn hseg_m).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hi_rhs2 : IntervalIntegrable (fun θ => (K * V⁻¹) * I_φ_fn (y, θ)) volume 0 1 := by
      have hc : ContinuousOn (fun θ => I_φ_fn (y, θ)) (Icc (0 : ℝ) 1) :=
        hIφ_c.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hy, hθ⟩)
      exact ((continuousOn_const.mul hc).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hm_θ := intervalIntegral.integral_mono_on zero_le_one hi_lhs
      ((continuous_const.intervalIntegrable (μ := volume) 0 1).add hi_rhs2) fun θ hθ => by
        have h2 := hstep2_avg ((1 - θ) • x₀ + θ • y) (hseg_m θ hθ)
        have heq_φ : (∫ φ in (0 : ℝ)..1, ∫ w in B, G ((1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w)) =
            I_φ_fn (y, θ) := by
          simp_rw [hIφ_def, hIw_def, hpt4_def]
        rwa [heq_φ] at h2
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable (μ := volume) 0 1) hi_rhs2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
        intervalIntegral.integral_const_mul] at hm_θ
    have hm_θ2 := mul_le_mul_of_nonneg_left hm_θ hK
    rw [hIθ_def]; dsimp only [C_mid]
    change f₀ x₀ ≤ (f₀ y + K * (V⁻¹ * ∫ w in B, g w)) + (K ^ 2 * V⁻¹) * ∫ θ in (0 : ℝ)..1, I_φ_fn (y, θ)
    have hs1' : f₀ x₀ ≤ f₀ y + K * ∫ θ in (0 : ℝ)..1, (g ∘ fun θ => (1 - θ) • x₀ + θ • y) θ := hs1
    linarith [hs1', hm_θ2,
      show K * ((V⁻¹ * ∫ w in B, g w) + (K * V⁻¹) * ∫ θ in (0 : ℝ)..1, I_φ_fn (y, θ)) =
        K * (V⁻¹ * ∫ w in B, g w) +
          (K ^ 2 * V⁻¹) * ∫ θ in (0 : ℝ)..1, I_φ_fn (y, θ) by ring]
  have hi_fy : IntegrableOn f₀ B volume := hf₀_cont.integrableOn_compact hB_cpt
  have hi_cmid : IntegrableOn (fun _ : Vec3 => C_mid) B volume :=
    continuousOn_const.integrableOn_compact hB_cpt
  have hi_Iθ : IntegrableOn I_θ_fn B volume := hIθ_c.integrableOn_compact hB_cpt
  have hm_y := setIntegral_mono_on (μ := volume) (f := fun _ : Vec3 => f₀ x₀)
    (g := fun y : Vec3 => (f₀ y + C_mid) + (K ^ 2 * V⁻¹) * I_θ_fn y)
    (continuousOn_const.integrableOn_compact hB_cpt)
    ((hi_fy.add hi_cmid).add (hi_Iθ.const_mul (K ^ 2 * V⁻¹)))
    measurableSet_closedBall hstep12_y
  have ha1 : (∫ y in B, ((f₀ y + C_mid) + (K ^ 2 * V⁻¹) * I_θ_fn y)) =
      (∫ y in B, (f₀ y + C_mid)) + ∫ y in B, (K ^ 2 * V⁻¹) * I_θ_fn y :=
    MeasureTheory.integral_add (μ := volume.restrict B)
      (hi_fy.add hi_cmid) (hi_Iθ.const_mul (K ^ 2 * V⁻¹))
  have ha2 : (∫ y in B, (f₀ y + C_mid)) = (∫ y in B, f₀ y) + ∫ _ in B, C_mid :=
    MeasureTheory.integral_add (μ := volume.restrict B) hi_fy hi_cmid
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, ha1, ha2,
      MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.integral_const_mul] at hm_y
  have hswap1 : (∫ y in B, I_θ_fn y) = ∫ θ in (0 : ℝ)..1, ∫ y in B, I_φ_fn (y, θ) := by
    simp_rw [hIθ_def, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_integral_swap ?_
    rw [Measure.prod_restrict]
    exact (hIφ_c.integrableOn_compact (hB_cpt.prod hI01_cpt)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hswap2 : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ y in B, I_φ_fn (y, θ)) = ∫ φ in (0 : ℝ)..1, ∫ y in B, I_w_fn ((y, θ), φ) := by
    intro θ hθ
    simp_rw [hIφ_def, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have hc_yφ : ContinuousOn (I_w_fn ∘ fun p : Vec3 × ℝ => ((p.1, θ), p.2))
        (B ×ˢ Icc (0 : ℝ) 1) :=
      hIw_c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨⟨hp.1, hθ⟩, hp.2⟩)
    exact (hc_yφ.integrableOn_compact (hB_cpt.prod hI01_cpt)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hswap_all : (∫ y in B, I_θ_fn y) =
      ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1, ∫ y in B, I_w_fn ((y, θ), φ) := by
    rw [hswap1]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    exact hswap2 θ hθ
  rw [hswap_all] at hm_y
  have hm_y2 := mul_le_mul_of_nonneg_left hm_y (inv_nonneg.mpr hV_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hm_y2
  simp_rw [hIw_def, hpt4_def] at hm_y2
  dsimp only [C_mid] at hm_y2
  have hdh := mul_le_mul_of_nonneg_left
    (double_homothety_closedBall_avg_le hR_s hx₀ hG_cont hG_nn) (sq_nonneg K)
  have hsim_c : V⁻¹ * (V * (K * (V⁻¹ * ∫ w in B, g w))) =
      K * (V⁻¹ * ∫ w in B, g w) := by field_simp [hV_pos.ne']
  have hrw : V⁻¹ * (((∫ y in B, f₀ y) + V * (K * (V⁻¹ * ∫ w in B, g w))) +
        (K ^ 2 * V⁻¹) * ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1,
          (∫ y in B, ∫ w in B, G ((1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w))) =
      V⁻¹ * (∫ y in B, f₀ y) +
        V⁻¹ * (V * (K * (V⁻¹ * ∫ w in B, g w))) +
        K ^ 2 * (V⁻¹ ^ 2 * ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1,
          (∫ y in B, ∫ w in B, G ((1 - φ) • ((1 - θ) • x₀ + θ • y) + φ • w))) := by ring
  linarith [hm_y2, hdh, hsim_c, hrw]

/-- Universal Sobolev embedding constant `C_sob(Λ, i)` in Equation **(5)**. -/
def sobolevCurvConst4 (Λ : ℝ) (i : ℕ) : ℝ :=
  (200 / Real.sqrt unitClosedBallVol3) * Λ ^ 3 * (2 * (i : ℝ) + 10) ^ 2

lemma sobolevCurvConst4_pos {Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) (i : ℕ) :
    0 < sobolevCurvConst4 Λ i := by
  unfold sobolevCurvConst4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hV_pos : 0 < Real.sqrt unitClosedBallVol3 := Real.sqrt_pos.mpr unitClosedBallVol3_pos
  positivity

/-- Pure algebraic consolidation for `sliceCurvMax4_le_sobolev4`. -/
lemma sobolevCurvConst4_poly_le {Λ D_t w₀ w₁ w₂ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) (i : ℕ)
    (hD_pos : 0 < D_t) (hw₀_nn : 0 ≤ w₀) (hw₁_nn : 0 ≤ w₁) (hw₂_nn : 0 ≤ w₂) :
    let K_v : ℝ := 1 / Real.sqrt unitClosedBallVol3
    let c₀ : ℝ := 2 * (i : ℝ) + 8
    let c₁ : ℝ := 2 * ((i + 1 : ℕ) : ℝ) + 8
    4 * K_v * Λ * (D_t * Real.sqrt D_t) * w₀ +
      4 * K_v * Λ ^ 2 * (Real.sqrt D_t * w₁ + c₀ * (D_t * Real.sqrt D_t) * w₀) +
      96 * K_v * Λ ^ 3 *
        ((Real.sqrt D_t)⁻¹ * w₂ + (c₁ + c₀) * Real.sqrt D_t * w₁ +
          c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀) ≤
      sobolevCurvConst4 Λ i *
        ((D_t * Real.sqrt D_t) * w₀ + Real.sqrt D_t * w₁ + (Real.sqrt D_t)⁻¹ * w₂) := by
  intro K_v c₀ c₁
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hKv_pos : 0 < K_v := div_pos one_pos (Real.sqrt_pos.mpr unitClosedBallVol3_pos)
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  unfold sobolevCurvConst4
  have hΛ13 : Λ ≤ Λ ^ 3 := by
    have h2 : 1 ≤ Λ ^ 2 := by nlinarith [hΛ]
    calc Λ = Λ * 1 := (mul_one Λ).symm
      _ ≤ Λ * Λ ^ 2 := mul_le_mul_of_nonneg_left h2 hΛ_pos.le
      _ = Λ ^ 3 := by ring
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := by
    calc Λ ^ 2 = Λ ^ 2 * 1 := (mul_one _).symm
      _ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ_ge1 (sq_nonneg Λ)
      _ = Λ ^ 3 := by ring
  let P_i : ℝ := (2 * (i : ℝ) + 10) ^ 2
  have hP_ge1 : 1 ≤ P_i := by
    dsimp [P_i]
    have h1 : 1 + (4 * (i : ℝ) ^ 2 + 40 * (i : ℝ) + 99) = (2 * (i : ℝ) + 10) ^ 2 := by ring
    have h2 : 0 ≤ 4 * (i : ℝ) ^ 2 + 40 * (i : ℝ) + 99 := by positivity
    linarith
  have hc0_le : c₀ ≤ P_i := by
    dsimp [c₀, P_i]
    have h1 : (2 * (i : ℝ) + 8) + (4 * (i : ℝ) ^ 2 + 38 * (i : ℝ) + 92) =
        (2 * (i : ℝ) + 10) ^ 2 := by ring
    have h2 : 0 ≤ 4 * (i : ℝ) ^ 2 + 38 * (i : ℝ) + 92 := by positivity
    linarith
  have hc10_le : c₁ + c₀ ≤ P_i := by
    dsimp [c₁, c₀, P_i]; push_cast
    have h1 : (2 * ((i : ℝ) + 1) + 8 + (2 * (i : ℝ) + 8)) +
        (4 * (i : ℝ) ^ 2 + 36 * (i : ℝ) + 82) = (2 * (i : ℝ) + 10) ^ 2 := by ring
    have h2 : 0 ≤ 4 * (i : ℝ) ^ 2 + 36 * (i : ℝ) + 82 := by positivity
    linarith
  have hc02_le : c₀ ^ 2 ≤ P_i := by
    dsimp [c₀, P_i]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hD32_nn : 0 ≤ D_t * Real.sqrt D_t := mul_nonneg hD_pos.le (Real.sqrt_nonneg _)
  have hD12_nn : 0 ≤ Real.sqrt D_t := Real.sqrt_nonneg _
  have hDm12_nn : 0 ≤ (Real.sqrt D_t)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let S_rhs : ℝ := (D_t * Real.sqrt D_t) * w₀ + Real.sqrt D_t * w₁ + (Real.sqrt D_t)⁻¹ * w₂
  have hS_rhs_nn : 0 ≤ S_rhs :=
    add_nonneg (add_nonneg (mul_nonneg hD32_nn hw₀_nn) (mul_nonneg hD12_nn hw₁_nn))
      (mul_nonneg hDm12_nn hw₂_nn)
  have hb0 : 4 * K_v * Λ * (D_t * Real.sqrt D_t) * w₀ ≤
      4 * K_v * Λ ^ 3 * P_i * S_rhs := by
    have h1 : Λ * 1 ≤ Λ ^ 3 * P_i := mul_le_mul hΛ13 hP_ge1 zero_le_one (by positivity)
    have h2 : (D_t * Real.sqrt D_t) * w₀ ≤ S_rhs := by
      dsimp [S_rhs]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hD12_nn hw₁_nn))
        (le_add_of_nonneg_right (mul_nonneg hDm12_nn hw₂_nn))
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * K_v))
      h2 (mul_nonneg hD32_nn hw₀_nn) (by positivity)
    have hl : 4 * K_v * (Λ * 1) * ((D_t * Real.sqrt D_t) * w₀) =
        4 * K_v * Λ * (D_t * Real.sqrt D_t) * w₀ := by ring
    have hr : 4 * K_v * (Λ ^ 3 * P_i) * S_rhs = 4 * K_v * Λ ^ 3 * P_i * S_rhs := by ring
    rwa [hl, hr] at hm
  have hb1 : 4 * K_v * Λ ^ 2 * (Real.sqrt D_t * w₁ + c₀ * (D_t * Real.sqrt D_t) * w₀) ≤
      4 * K_v * Λ ^ 3 * P_i * S_rhs := by
    have ha_1 : Real.sqrt D_t * w₁ ≤ P_i * (Real.sqrt D_t * w₁) := by
      simpa using mul_le_mul_of_nonneg_right hP_ge1 (mul_nonneg hD12_nn hw₁_nn)
    have ha_0 : c₀ * (D_t * Real.sqrt D_t) * w₀ ≤ P_i * ((D_t * Real.sqrt D_t) * w₀) := by
      have hm := mul_le_mul_of_nonneg_right hc0_le (mul_nonneg hD32_nn hw₀_nn)
      have hl : c₀ * ((D_t * Real.sqrt D_t) * w₀) = c₀ * (D_t * Real.sqrt D_t) * w₀ := by ring
      rwa [hl] at hm
    have h_in : Real.sqrt D_t * w₁ + c₀ * (D_t * Real.sqrt D_t) * w₀ ≤ P_i * S_rhs := by
      have hs := add_le_add ha_1 ha_0
      have hextra : 0 ≤ P_i * ((Real.sqrt D_t)⁻¹ * w₂) :=
        mul_nonneg (le_trans zero_le_one hP_ge1) (mul_nonneg hDm12_nn hw₂_nn)
      have hr : P_i * (Real.sqrt D_t * w₁) + P_i * ((D_t * Real.sqrt D_t) * w₀) +
          P_i * ((Real.sqrt D_t)⁻¹ * w₂) = P_i * S_rhs := by dsimp [S_rhs]; ring
      linarith
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_left hΛ23 (by positivity : 0 ≤ 4 * K_v))
      h_in
      (add_nonneg (mul_nonneg hD12_nn hw₁_nn) (mul_nonneg (mul_nonneg hc₀_nn hD32_nn) hw₀_nn))
      (by positivity)
    have hr : 4 * K_v * Λ ^ 3 * (P_i * S_rhs) = 4 * K_v * Λ ^ 3 * P_i * S_rhs := by ring
    rwa [hr] at hm
  have hb2 : 96 * K_v * Λ ^ 3 *
        ((Real.sqrt D_t)⁻¹ * w₂ + (c₁ + c₀) * Real.sqrt D_t * w₁ +
          c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀) ≤
      96 * K_v * Λ ^ 3 * P_i * S_rhs := by
    have ha_2 : (Real.sqrt D_t)⁻¹ * w₂ ≤ P_i * ((Real.sqrt D_t)⁻¹ * w₂) := by
      simpa using mul_le_mul_of_nonneg_right hP_ge1 (mul_nonneg hDm12_nn hw₂_nn)
    have ha_1 : (c₁ + c₀) * Real.sqrt D_t * w₁ ≤ P_i * (Real.sqrt D_t * w₁) := by
      have hm := mul_le_mul_of_nonneg_right hc10_le (mul_nonneg hD12_nn hw₁_nn)
      have hl : (c₁ + c₀) * (Real.sqrt D_t * w₁) = (c₁ + c₀) * Real.sqrt D_t * w₁ := by ring
      rwa [hl] at hm
    have ha_0 : c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀ ≤ P_i * ((D_t * Real.sqrt D_t) * w₀) := by
      have hm := mul_le_mul_of_nonneg_right hc02_le (mul_nonneg hD32_nn hw₀_nn)
      have hl : c₀ ^ 2 * ((D_t * Real.sqrt D_t) * w₀) = c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀ := by ring
      rwa [hl] at hm
    have h_in : (Real.sqrt D_t)⁻¹ * w₂ + (c₁ + c₀) * Real.sqrt D_t * w₁ +
          c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀ ≤ P_i * S_rhs := by
      have hs := add_le_add (add_le_add ha_2 ha_1) ha_0
      have hr : P_i * ((Real.sqrt D_t)⁻¹ * w₂) + P_i * (Real.sqrt D_t * w₁) +
          P_i * ((D_t * Real.sqrt D_t) * w₀) = P_i * S_rhs := by dsimp [S_rhs]; ring
      rwa [hr] at hs
    have hm := mul_le_mul_of_nonneg_left h_in (by positivity : 0 ≤ 96 * K_v * Λ ^ 3)
    have hr : 96 * K_v * Λ ^ 3 * (P_i * S_rhs) = 96 * K_v * Λ ^ 3 * P_i * S_rhs := by ring
    rwa [hr] at hm
  have hsum := add_le_add (add_le_add hb0 hb1) hb2
  have hr : 4 * K_v * Λ ^ 3 * P_i * S_rhs + 4 * K_v * Λ ^ 3 * P_i * S_rhs +
      96 * K_v * Λ ^ 3 * P_i * S_rhs = 104 * K_v * Λ ^ 3 * P_i * S_rhs := by ring
  rw [hr] at hsum
  have h104_le_200 : 104 * K_v * Λ ^ 3 * P_i * S_rhs ≤
      (200 / Real.sqrt unitClosedBallVol3) * Λ ^ 3 * (2 * (i : ℝ) + 10) ^ 2 * S_rhs := by
    have hm := mul_le_mul_of_nonneg_right (by norm_num : (104 : ℝ) ≤ 200)
      (mul_nonneg (mul_nonneg (mul_nonneg hKv_pos.le (pow_nonneg hΛ_pos.le 3))
        (le_trans zero_le_one hP_ge1)) hS_rhs_nn)
    have hl : 104 * (K_v * Λ ^ 3 * P_i * S_rhs) = 104 * K_v * Λ ^ 3 * P_i * S_rhs := by ring
    have hr2 : 200 * (K_v * Λ ^ 3 * P_i * S_rhs) =
        (200 / Real.sqrt unitClosedBallVol3) * Λ ^ 3 * (2 * (i : ℝ) + 10) ^ 2 * S_rhs := by
      dsimp only [K_v, P_i]; ring
    rwa [hl, hr2] at hm
  exact le_trans hsum h104_le_200

set_option maxHeartbeats 400000 in
/-- **Christoffel-Free Sobolev Inequality (5) on Shrinking Slices (`sliceCurvMax4_le_sobolev4`)**:
For every rank `i : ℕ`, any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`Λ ≥ 2`), and every
`t ∈ [-R, 0)`, setting `D_t = (-t)⁻¹ + H(t)`,
`u_i(t) ≤ sobolevCurvConst4 Λ i *
   ((D_t * Real.sqrt D_t) * w_i(t) + Real.sqrt D_t * w_{i+1}(t) + (Real.sqrt D_t)⁻¹ * w_{i+2}(t))`. -/
theorem sliceCurvMax4_le_sobolev4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    let D_t := (-t)⁻¹ + windowDeformationMax4 dev Φ t
    sliceCurvMax4 g4 i t ≤
      sobolevCurvConst4 Λ i *
        ((D_t * Real.sqrt D_t) * sliceCurvEnergy4 g4 i t +
          Real.sqrt D_t * sliceCurvEnergy4 g4 (i + 1) t +
          (Real.sqrt D_t)⁻¹ * sliceCurvEnergy4 g4 (i + 2) t) := by
  intro g4 D_t
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  let τ : ℝ := -t
  have hτ_pos : 0 < τ := neg_pos.mpr ht.2
  let H : ℝ := windowDeformationMax4 dev Φ t
  have hH_nn : 0 ≤ H := by
    obtain ⟨_, hnn, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos (by dsimp [τ]; linarith [ht.1])
    exact hnn t ⟨ht.1, by dsimp [τ]; linarith⟩
  have hD_ge : τ⁻¹ ≤ D_t := by dsimp [D_t, τ, H]; linarith
  have hD_pos : 0 < D_t := lt_of_lt_of_le (inv_pos.mpr hτ_pos) hD_ge
  let a : ℝ := D_t⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hD_pos
  have ha_le : a ≤ τ := by
    dsimp [a]
    simpa using inv_anti₀ (inv_pos.mpr hτ_pos) hD_ge
  have haH_le1 : a * H ≤ 1 := by
    dsimp [a]
    rw [inv_mul_le_one₀ hD_pos]
    dsimp [D_t, H]; linarith [inv_pos.mpr hτ_pos]
  let f : ℕ → Vec3 → ℝ := fun k x => curvNorm4 g4 k (mkSpacetimePt4 t x)
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Metric.closedBall (0 : Vec3) τ) :=
    fun k => curvNorm4_continuousOn_slice dev W k ht
  have hf_nn : ∀ k : ℕ, ∀ x : Vec3, 0 ≤ f k x := fun k x => by
    dsimp [f]; rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
  have hB0_ne : (Metric.closedBall (0 : Vec3) τ).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hτ_pos.le⟩
  unfold sliceCurvMax4
  refine csSup_le (hB0_ne.image _) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  let c := (1 - a / (2 * τ)) • x₀
  let R_s := a / 2
  have hR_s_pos : 0 < R_s := half_pos ha_pos
  obtain ⟨hx₀_B, hB_sub, hB_diam⟩ := shifted_interior_closedBall_props hτ_pos ha_pos ha_le hx₀
  let B := Metric.closedBall c R_s
  have hB_cpt : IsCompact B := isCompact_closedBall c R_s
  have hI01_cpt : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  let V := (volume : Measure Vec3).real B
  have hV_eq : V = (a / 2) ^ 3 * unitClosedBallVol3 := closedBall_vol3_eq c hR_s_pos.le
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos (pow_pos hR_s_pos 3) unitClosedBallVol3_pos
  have hinv_sqrtV_le : (Real.sqrt V)⁻¹ ≤
      (4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t) := by
    have hV1_pos : 0 < unitClosedBallVol3 := unitClosedBallVol3_pos
    have hrtV_eq : Real.sqrt V =
        (a * Real.sqrt a) / (2 * Real.sqrt 2) * Real.sqrt unitClosedBallVol3 := by
      rw [hV_eq, Real.sqrt_mul (pow_nonneg hR_s_pos.le 3)]
      have h1 : (a / 2) ^ 3 = (a / 2) ^ 2 * (a / 2) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_s_pos.le, Real.sqrt_div ha_pos.le 2]
      dsimp [R_s]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have ha_inv : (a * Real.sqrt a)⁻¹ = D_t * Real.sqrt D_t := by
      dsimp [a]
      rw [Real.sqrt_inv, mul_inv, inv_inv, inv_inv]
    rw [hrtV_eq]
    have hrt2_le : 2 * Real.sqrt (2 : ℝ) ≤ 4 := by
      have h2 : Real.sqrt (2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hrew : ((a * Real.sqrt a) / (2 * Real.sqrt 2) * Real.sqrt unitClosedBallVol3)⁻¹ =
        ((2 * Real.sqrt 2) / Real.sqrt unitClosedBallVol3) * (a * Real.sqrt a)⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr hV1_pos).ne', ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hrew, ha_inv]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hrt2_le (Real.sqrt_nonneg _))
      (mul_nonneg hD_pos.le (Real.sqrt_nonneg _))
  -- Compare `L²(B)` and `L¹(B)` of `f k` against `w_k(t)`.
  have hf_l2_le : ∀ k : ℕ, Real.sqrt (∫ z in B, (f k z) ^ 2) ≤ Λ * sliceCurvEnergy4 g4 k t := by
    intro k
    obtain ⟨_, hcone_sub, hvac, _, _, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
    have hSk_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W k).1
    have hslice_cone : ∀ z ∈ Metric.closedBall (0 : Vec3) τ,
        mkSpacetimePt4 t z ∈ shrinkingCone4 R := by
      intro z hz
      have hz_le : ‖z‖ ≤ -t := by simpa [Metric.mem_closedBall, τ] using hz
      exact ⟨by simpa using ht.1, by simpa using ht.2,
        by simpa [spatialPart4_mkSpacetimePt4] using hz_le⟩
    have hslice_adm : ∀ z ∈ Metric.closedBall (0 : Vec3) τ,
        mkSpacetimePt4 t z ∈ windowAdmOpen4 W := fun z hz => hcone_sub (hslice_cone z hz)
    have hint_full : IntegrableOn
        (fun z : Vec3 => curvNormSq4 g4 k (mkSpacetimePt4 t z) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t z))
        (Metric.closedBall (0 : Vec3) τ) volume := by
      have hc1 := hSk_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
      have hc2 := hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
      exact (hc1.mul hc2).integrableOn_compact (isCompact_closedBall (0 : Vec3) τ)
    have hm1 := setIntegral_mono_on
      (f := fun z : Vec3 => (f k z) ^ 2)
      ((((hf_cont k).mono hB_sub).pow 2).integrableOn_compact hB_cpt)
      ((hint_full.mono_set hB_sub).const_mul (Λ ^ 2))
      measurableSet_closedBall fun z hz => by
        have hz0 := hB_sub hz
        have hp_cone := hslice_cone z hz0
        have hp_adm := hslice_adm z hz0
        have hS_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1
          (iteratedCovRiemannGen4 g4 k (mkSpacetimePt4 t z))
        have hd_low := (sliceSpatialDensity4_bounds dev hΛ W hp_cone).1
        dsimp only [f]
        rw [curvNorm4_sq g4 k _ hS_nn]
        have hS_nn' : 0 ≤ curvNormSq4 g4 k (mkSpacetimePt4 t z) := hS_nn
        have hm := mul_le_mul_of_nonneg_left hd_low hS_nn'
        have hm2 := mul_le_mul_of_nonneg_left hm (sq_nonneg Λ)
        have hsim : Λ ^ 2 * (curvNormSq4 g4 k (mkSpacetimePt4 t z) * Λ⁻¹ ^ 2) =
            curvNormSq4 g4 k (mkSpacetimePt4 t z) := by
          field_simp [hΛ_pos.ne']
        rwa [hsim] at hm2
    rw [MeasureTheory.integral_const_mul] at hm1
    have hm2 : (∫ z in B, curvNormSq4 g4 k (mkSpacetimePt4 t z) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t z)) ≤ sliceCurvEnergySq4 g4 k t := by
      unfold sliceCurvEnergySq4
      refine setIntegral_mono_set hint_full
        (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ?_)
        (Eventually.of_forall hB_sub)
      have hp_adm := hslice_adm z hz
      exact mul_nonneg (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1
        (iteratedCovRiemannGen4 g4 k (mkSpacetimePt4 t z)))
        (Real.sqrt_nonneg _)
    have hsq_le : (∫ z in B, (f k z) ^ 2) ≤ (Λ * sliceCurvEnergy4 g4 k t) ^ 2 := by
      have hE_nn := sliceCurvEnergySq4_nonneg dev W k ht
      calc (∫ z in B, (f k z) ^ 2)
          ≤ Λ ^ 2 * sliceCurvEnergySq4 g4 k t :=
            le_trans hm1 (mul_le_mul_of_nonneg_left hm2 (sq_nonneg Λ))
        _ = (Λ * sliceCurvEnergy4 g4 k t) ^ 2 := by
            unfold sliceCurvEnergy4; rw [mul_pow, Real.sq_sqrt hE_nn]
    have hrhs_nn : 0 ≤ Λ * sliceCurvEnergy4 g4 k t :=
      mul_nonneg hΛ_pos.le (by unfold sliceCurvEnergy4; exact Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hf_avg_le : ∀ k : ℕ,
      V⁻¹ * (∫ z in B, f k z) ≤
        (4 / Real.sqrt unitClosedBallVol3) * Λ * (D_t * Real.sqrt D_t) * sliceCurvEnergy4 g4 k t := by
    intro k
    have hcs := closedBall_l1_le_sqrt_vol_mul_l2 c hR_s_pos.le ((hf_cont k).mono hB_sub)
    have hm := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hV_pos.le)
    have hV_simp : V⁻¹ * Real.sqrt V = (Real.sqrt V)⁻¹ := by
      have hrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
      nth_rw 1 [← Real.sq_sqrt hV_pos.le]
      field_simp [hrt_pos.ne']
    have h1 : V⁻¹ * (∫ z in B, f k z) ≤ (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (f k z) ^ 2) := by
      calc V⁻¹ * (∫ z in B, f k z)
          ≤ V⁻¹ * (Real.sqrt V * Real.sqrt (∫ z in B, (f k z) ^ 2)) := hm
        _ = (V⁻¹ * Real.sqrt V) * Real.sqrt (∫ z in B, (f k z) ^ 2) := by ring
        _ = (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (f k z) ^ 2) := by rw [hV_simp]
    have h2 := mul_le_mul hinv_sqrtV_le (hf_l2_le k) (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg hD_pos.le (Real.sqrt_nonneg _)))
    calc V⁻¹ * (∫ z in B, f k z)
        ≤ ((4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t)) *
            (Λ * sliceCurvEnergy4 g4 k t) := le_trans h1 h2
      _ = (4 / Real.sqrt unitClosedBallVol3) * Λ * (D_t * Real.sqrt D_t) *
            sliceCurvEnergy4 g4 k t := by ring
  -- Expand `f i x₀` in two steps over `y ∈ B` and `w ∈ B`.
  let c₀ : ℝ := 2 * (i : ℝ) + 8
  let c₁ : ℝ := 2 * ((i + 1 : ℕ) : ℝ) + 8
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  let g_fn : Vec3 → ℝ := fun z => f (i + 1) z + c₀ * H * f i z
  obtain ⟨G_fn, hG_def⟩ : ∃ fn : Vec3 → ℝ, fn = fun z =>
      (f (i + 2) z + c₁ * H * f (i + 1) z) + c₀ * H * (f (i + 1) z + c₀ * H * f i z) := ⟨_, rfl⟩
  have hg_cont : ContinuousOn g_fn B :=
    ((hf_cont (i + 1)).mono hB_sub).add (continuousOn_const.mul ((hf_cont i).mono hB_sub))
  have hG_cont : ContinuousOn G_fn B := by
    rw [hG_def]
    exact (((hf_cont (i + 2)).mono hB_sub).add (continuousOn_const.mul ((hf_cont (i + 1)).mono hB_sub))).add
      (continuousOn_const.mul (((hf_cont (i + 1)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont i).mono hB_sub))))
  have hg_nn : ∀ z : Vec3, 0 ≤ g_fn z := fun z =>
    add_nonneg (hf_nn (i + 1) z) (mul_nonneg (mul_nonneg hc₀_nn hH_nn) (hf_nn i z))
  have hG_nn : ∀ z : Vec3, 0 ≤ G_fn z := fun z => by
    rw [hG_def]
    exact add_nonneg
      (add_nonneg (hf_nn (i + 2) z) (mul_nonneg (mul_nonneg hc₁_nn hH_nn) (hf_nn (i + 1) z)))
      (mul_nonneg (mul_nonneg hc₀_nn hH_nn)
        (add_nonneg (hf_nn (i + 1) z) (mul_nonneg (mul_nonneg hc₀_nn hH_nn) (hf_nn i z))))
  -- Pointwise 1-step segment bounds on `B`.
  have hstep1 : ∀ y ∈ B,
      f i x₀ ≤ f i y + Λ * a * ∫ θ in (0 : ℝ)..1, g_fn ((1 - θ) • x₀ + θ • y) := by
    intro y hy
    have hseg := curvNorm4_segment_le dev hΛ W i ht hx₀ (hB_sub hy)
    have hdiam := hB_diam x₀ hx₀_B y hy
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, g_fn ((1 - θ) • x₀ + θ • y) :=
      intervalIntegral.integral_nonneg zero_le_one fun θ _ => hg_nn _
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiam hΛ_pos.le) hint_nn
    exact le_trans hseg (by dsimp [f, g_fn, c₀, H]; linarith)
  have hstep2 : ∀ z₁ ∈ B, ∀ w ∈ B,
      g_fn z₁ ≤ g_fn w + Λ * a * ∫ φ in (0 : ℝ)..1, G_fn ((1 - φ) • z₁ + φ • w) := by
    intro z₁ hz₁ w hw
    have hdiam := hB_diam z₁ hz₁ w hw
    have hs_a := curvNorm4_segment_le dev hΛ W (i + 1) ht (hB_sub hz₁) (hB_sub hw)
    have hs_b := curvNorm4_segment_le dev hΛ W i ht (hB_sub hz₁) (hB_sub hw)
    let I_a : ℝ := ∫ φ in (0 : ℝ)..1,
      (f (i + 2) ((1 - φ) • z₁ + φ • w) + c₁ * H * f (i + 1) ((1 - φ) • z₁ + φ • w))
    let I_b : ℝ := ∫ φ in (0 : ℝ)..1,
      (f (i + 1) ((1 - φ) • z₁ + φ • w) + c₀ * H * f i ((1 - φ) • z₁ + φ • w))
    have hIa_nn : 0 ≤ I_a := intervalIntegral.integral_nonneg zero_le_one fun φ _ =>
      add_nonneg (hf_nn _ _) (mul_nonneg (mul_nonneg hc₁_nn hH_nn) (hf_nn _ _))
    have hIb_nn : 0 ≤ I_b := intervalIntegral.integral_nonneg zero_le_one fun φ _ =>
      add_nonneg (hf_nn _ _) (mul_nonneg (mul_nonneg hc₀_nn hH_nn) (hf_nn _ _))
    have hs_a' : f (i + 1) z₁ ≤ f (i + 1) w + Λ * a * I_a := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam hΛ_pos.le) hIa_nn
      exact le_trans hs_a (by dsimp [f, I_a, c₁, H]; linarith)
    have hs_b' : f i z₁ ≤ f i w + Λ * a * I_b := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam hΛ_pos.le) hIb_nn
      exact le_trans hs_b (by dsimp [f, I_b, c₀, H]; linarith)
    have hseg_c : Continuous (fun φ : ℝ => (1 - φ) • z₁ + φ • w) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_m : ∀ φ ∈ Icc (0 : ℝ) 1, (1 - φ) • z₁ + φ • w ∈ B := fun φ hφ =>
      convex_closedBall c R_s hz₁ hw (sub_nonneg.mpr hφ.2) hφ.1 (by ring)
    have hi_a : IntervalIntegrable
        (fun φ => f (i + 2) ((1 - φ) • z₁ + φ • w) + c₁ * H * f (i + 1) ((1 - φ) • z₁ + φ • w))
        volume 0 1 := by
      refine ((((((hf_cont (i + 2)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont (i + 1)).mono hB_sub)))).comp
        hseg_c.continuousOn hseg_m).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hi_b : IntervalIntegrable
        (fun φ => f (i + 1) ((1 - φ) • z₁ + φ • w) + c₀ * H * f i ((1 - φ) • z₁ + φ • w))
        volume 0 1 := by
      refine ((((((hf_cont (i + 1)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont i).mono hB_sub)))).comp
        hseg_c.continuousOn hseg_m).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hI_comb : I_a + (c₀ * H) * I_b =
        ∫ φ in (0 : ℝ)..1, G_fn ((1 - φ) • z₁ + φ • w) := by
      dsimp [I_a, I_b]; simp_rw [hG_def]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_a (hi_b.const_mul _)]
    have hm_b := mul_le_mul_of_nonneg_left hs_b' (mul_nonneg hc₀_nn hH_nn)
    have hsum_ab := add_le_add hs_a' hm_b
    have hrw_rhs : (f (i + 1) w + Λ * a * I_a) + (c₀ * H) * (f i w + Λ * a * I_b) =
        (f (i + 1) w + c₀ * H * f i w) + Λ * a * (I_a + (c₀ * H) * I_b) := by ring
    rw [hrw_rhs, hI_comb] at hsum_ab
    exact hsum_ab
  have hcomb_dh := two_step_segment_closedBall_avg_le hR_s_pos (mul_nonneg hΛ_pos.le ha_pos.le)
    hx₀_B ((hf_cont i).mono hB_sub) hg_cont hG_cont (fun z _ => hG_nn z) hstep1 hstep2
  have hG_l2_le :
      Real.sqrt (∫ z in B, (G_fn z) ^ 2) ≤
        2 * Λ * (sliceCurvEnergy4 g4 (i + 2) t +
          (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
          c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t) := by
    have hpw : ∀ z ∈ B,
        (G_fn z) ^ 2 ≤ 3 * (((f (i + 2) z) ^ 2 +
          ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2) := by
      intro z _
      have hG_eq : G_fn z =
          f (i + 2) z + ((c₁ + c₀) * H) * f (i + 1) z + (c₀ ^ 2 * H ^ 2) * f i z := by
        rw [hG_def]; ring
      rw [hG_eq]
      have hdiff : 3 * (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2) +
            (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2) -
          (f (i + 2) z + ((c₁ + c₀) * H) * f (i + 1) z + (c₀ ^ 2 * H ^ 2) * f i z) ^ 2 =
          (f (i + 2) z - ((c₁ + c₀) * H) * f (i + 1) z) ^ 2 +
            (f (i + 2) z - (c₀ ^ 2 * H ^ 2) * f i z) ^ 2 +
            (((c₁ + c₀) * H) * f (i + 1) z - (c₀ ^ 2 * H ^ 2) * f i z) ^ 2 := by ring
      have hnn := add_nonneg (add_nonneg (sq_nonneg (f (i + 2) z - ((c₁ + c₀) * H) * f (i + 1) z))
        (sq_nonneg (f (i + 2) z - (c₀ ^ 2 * H ^ 2) * f i z)))
        (sq_nonneg (((c₁ + c₀) * H) * f (i + 1) z - (c₀ ^ 2 * H ^ 2) * f i z))
      linarith
    have hi2 : IntegrableOn (fun z => (f (i + 2) z) ^ 2) B volume :=
      (((hf_cont (i + 2)).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi1 : IntegrableOn (fun z => (f (i + 1) z) ^ 2) B volume :=
      (((hf_cont (i + 1)).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi0 : IntegrableOn (fun z => (f i z) ^ 2) B volume :=
      (((hf_cont i).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi_rhs : IntegrableOn
        (fun z => 3 * (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2)) B volume :=
      (((hi2.add (hi1.const_mul (((c₁ + c₀) * H) ^ 2))).add
        (hi0.const_mul ((c₀ ^ 2 * H ^ 2) ^ 2))).const_mul 3)
    have hm := setIntegral_mono_on (μ := volume)
      (f := fun z => (G_fn z) ^ 2)
      (g := fun z => 3 * (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2) +
        (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2))
      ((hG_cont.pow 2).integrableOn_compact hB_cpt) hi_rhs measurableSet_closedBall hpw
    have hadd1 : (∫ z in B, (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2)) =
        (∫ z in B, ((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2)) +
          ∫ z in B, (c₀ ^ 2 * H ^ 2) ^ 2 * (f i z) ^ 2 :=
      MeasureTheory.integral_add (μ := volume.restrict B)
        (hi2.add (hi1.const_mul (((c₁ + c₀) * H) ^ 2))) (hi0.const_mul ((c₀ ^ 2 * H ^ 2) ^ 2))
    have hadd2 : (∫ z in B, ((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2)) =
        (∫ z in B, (f (i + 2) z) ^ 2) + ∫ z in B, ((c₁ + c₀) * H) ^ 2 * (f (i + 1) z) ^ 2 :=
      MeasureTheory.integral_add (μ := volume.restrict B)
        hi2 (hi1.const_mul (((c₁ + c₀) * H) ^ 2))
    rw [MeasureTheory.integral_const_mul, hadd1, hadd2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    let S_sum : ℝ := sliceCurvEnergy4 g4 (i + 2) t +
      (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
      c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t
    have hw0_nn' : 0 ≤ sliceCurvEnergy4 g4 i t := by unfold sliceCurvEnergy4; exact Real.sqrt_nonneg _
    have hw1_nn' : 0 ≤ sliceCurvEnergy4 g4 (i + 1) t := by unfold sliceCurvEnergy4; exact Real.sqrt_nonneg _
    have hw2_nn' : 0 ≤ sliceCurvEnergy4 g4 (i + 2) t := by unfold sliceCurvEnergy4; exact Real.sqrt_nonneg _
    have hS_nn : 0 ≤ S_sum := by dsimp [S_sum]; positivity
    have hl2_2 : (∫ z in B, (f (i + 2) z) ^ 2) ≤ (Λ * sliceCurvEnergy4 g4 (i + 2) t) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hf_l2_le (i + 2)) 2
      rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)] at h
    have hl2_1 : (∫ z in B, (f (i + 1) z) ^ 2) ≤ (Λ * sliceCurvEnergy4 g4 (i + 1) t) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hf_l2_le (i + 1)) 2
      rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)] at h
    have hl2_0 : (∫ z in B, (f i z) ^ 2) ≤ (Λ * sliceCurvEnergy4 g4 i t) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hf_l2_le i) 2
      rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)] at h
    have hsq_all : (∫ z in B, (G_fn z) ^ 2) ≤ (2 * Λ * S_sum) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hl2_1 (sq_nonneg ((c₁ + c₀) * H))
      have hm0 := mul_le_mul_of_nonneg_left hl2_0 (sq_nonneg (c₀ ^ 2 * H ^ 2))
      have hsum3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hl2_2 hm1) hm0)
        (by norm_num : (0 : ℝ) ≤ 3)
      have h3_le_4 :
          3 * (((Λ * sliceCurvEnergy4 g4 (i + 2) t) ^ 2 +
              ((c₁ + c₀) * H) ^ 2 * (Λ * sliceCurvEnergy4 g4 (i + 1) t) ^ 2) +
              (c₀ ^ 2 * H ^ 2) ^ 2 * (Λ * sliceCurvEnergy4 g4 i t) ^ 2) ≤
            (2 * Λ * S_sum) ^ 2 := by
        let X := Λ * sliceCurvEnergy4 g4 (i + 2) t
        let Y := (c₁ + c₀) * H * (Λ * sliceCurvEnergy4 g4 (i + 1) t)
        let Z := c₀ ^ 2 * H ^ 2 * (Λ * sliceCurvEnergy4 g4 i t)
        have hX : 0 ≤ X := mul_nonneg hΛ_pos.le hw2_nn'
        have hY : 0 ≤ Y := mul_nonneg (mul_nonneg (add_nonneg hc₁_nn hc₀_nn) hH_nn) (mul_nonneg hΛ_pos.le hw1_nn')
        have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (sq_nonneg c₀) (sq_nonneg H)) (mul_nonneg hΛ_pos.le hw0_nn')
        have hid : (2 * Λ * S_sum) ^ 2 -
            3 * (((Λ * sliceCurvEnergy4 g4 (i + 2) t) ^ 2 +
              ((c₁ + c₀) * H) ^ 2 * (Λ * sliceCurvEnergy4 g4 (i + 1) t) ^ 2) +
              (c₀ ^ 2 * H ^ 2) ^ 2 * (Λ * sliceCurvEnergy4 g4 i t) ^ 2) =
            X ^ 2 + Y ^ 2 + Z ^ 2 + 8 * (X * Y + X * Z + Y * Z) := by
          dsimp only [S_sum, X, Y, Z]; ring
        have hpos_rem : 0 ≤ X ^ 2 + Y ^ 2 + Z ^ 2 + 8 * (X * Y + X * Z + Y * Z) := by positivity
        linarith
      exact le_trans hm (le_trans hsum3 h3_le_4)
    have hrhs_nn : 0 ≤ 2 * Λ * S_sum := mul_nonneg (by positivity) hS_nn
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_all
  -- Collect Terms 0, 1, 2 using `a = D_t⁻¹` and `a * H ≤ 1`.
  let K_v : ℝ := 1 / Real.sqrt unitClosedBallVol3
  have hKv_pos : 0 < K_v := div_pos zero_lt_one (Real.sqrt_pos.mpr unitClosedBallVol3_pos)
  let w₀ := sliceCurvEnergy4 g4 i t
  let w₁ := sliceCurvEnergy4 g4 (i + 1) t
  let w₂ := sliceCurvEnergy4 g4 (i + 2) t
  have hw₀_nn : 0 ≤ w₀ := by unfold w₀ sliceCurvEnergy4; exact Real.sqrt_nonneg _
  have hw₁_nn : 0 ≤ w₁ := by unfold w₁ sliceCurvEnergy4; exact Real.sqrt_nonneg _
  have hw₂_nn : 0 ≤ w₂ := by unfold w₂ sliceCurvEnergy4; exact Real.sqrt_nonneg _
  have ha_D32 : a * (D_t * Real.sqrt D_t) = Real.sqrt D_t := by
    dsimp [a]; field_simp [hD_pos.ne']
  have ha2_D32 : a ^ 2 * (D_t * Real.sqrt D_t) = (Real.sqrt D_t)⁻¹ := by
    dsimp [a]
    have hrt_pos : 0 < Real.sqrt D_t := Real.sqrt_pos.mpr hD_pos
    have hsq : Real.sqrt D_t ^ 2 = D_t := Real.sq_sqrt hD_pos.le
    field_simp [hD_pos.ne', hrt_pos.ne']
    linarith [show D_t * (Real.sqrt D_t) ^ 2 = D_t ^ 2 by rw [hsq]; ring]
  have hT0 : V⁻¹ * (∫ y in B, f i y) ≤ 4 * K_v * Λ * (D_t * Real.sqrt D_t) * w₀ := by
    have h := hf_avg_le i
    have hrw : (4 / Real.sqrt unitClosedBallVol3) * Λ * (D_t * Real.sqrt D_t) *
        sliceCurvEnergy4 g4 i t = 4 * K_v * Λ * (D_t * Real.sqrt D_t) * w₀ := by
      dsimp only [K_v, w₀]; ring
    rwa [hrw] at h
  have hT1 : Λ * a * (V⁻¹ * ∫ w in B, g_fn w) ≤
      4 * K_v * Λ ^ 2 * (Real.sqrt D_t * w₁ + c₀ * (D_t * Real.sqrt D_t) * w₀) := by
    have hg_split : (∫ w in B, g_fn w) =
        (∫ w in B, f (i + 1) w) + (c₀ * H) * ∫ w in B, f i w := by
      dsimp only [g_fn]
      have hi_1 : IntegrableOn (f (i + 1)) B volume := ((hf_cont (i + 1)).mono hB_sub).integrableOn_compact hB_cpt
      have hi_0 : IntegrableOn (f i) B volume := ((hf_cont i).mono hB_sub).integrableOn_compact hB_cpt
      have ha_g : (∫ w in B, (f (i + 1) w + c₀ * H * f i w)) =
          (∫ w in B, f (i + 1) w) + ∫ w in B, (c₀ * H) * f i w :=
        MeasureTheory.integral_add (μ := volume.restrict B) hi_1 (hi_0.const_mul (c₀ * H))
      rw [ha_g, MeasureTheory.integral_const_mul]
    rw [hg_split]
    have h1 := hf_avg_le (i + 1)
    have h0 := hf_avg_le i
    have hsplit_v : Λ * a * (V⁻¹ * ((∫ w in B, f (i + 1) w) + (c₀ * H) * ∫ w in B, f i w)) =
        Λ * a * (V⁻¹ * ∫ w in B, f (i + 1) w) +
          Λ * c₀ * ((a * H) * (V⁻¹ * ∫ w in B, f i w)) := by ring
    rw [hsplit_v]
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hΛ_pos.le ha_pos.le)
    have hm0_a := mul_le_mul haH_le1 h0 (mul_nonneg (inv_nonneg.mpr hV_pos.le)
      (setIntegral_nonneg measurableSet_closedBall fun z _ => hf_nn i z)) zero_le_one
    have hm0 := mul_le_mul_of_nonneg_left hm0_a (mul_nonneg hΛ_pos.le hc₀_nn)
    have hrw1 : Λ * a * ((4 / Real.sqrt unitClosedBallVol3) * Λ * (D_t * Real.sqrt D_t) * sliceCurvEnergy4 g4 (i + 1) t) =
        4 * K_v * Λ ^ 2 * ((a * (D_t * Real.sqrt D_t)) * w₁) := by
      dsimp only [K_v, w₁]; ring
    rw [hrw1, ha_D32] at hm1
    have hrw0 : Λ * c₀ * (1 * ((4 / Real.sqrt unitClosedBallVol3) * Λ * (D_t * Real.sqrt D_t) * sliceCurvEnergy4 g4 i t)) =
        4 * K_v * Λ ^ 2 * (c₀ * (D_t * Real.sqrt D_t) * w₀) := by
      dsimp only [K_v, w₀]; ring
    rw [hrw0] at hm0
    have hrw_sum : 4 * K_v * Λ ^ 2 * (Real.sqrt D_t * w₁) +
        4 * K_v * Λ ^ 2 * (c₀ * (D_t * Real.sqrt D_t) * w₀) =
        4 * K_v * Λ ^ 2 * (Real.sqrt D_t * w₁ + c₀ * (D_t * Real.sqrt D_t) * w₀) := by ring
    rw [← hrw_sum]
    exact add_le_add hm1 hm0
  have hT2 : (Λ * a) ^ 2 * (12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G_fn z) ^ 2)) ≤
      96 * K_v * Λ ^ 3 *
        ((Real.sqrt D_t)⁻¹ * w₂ +
          (c₁ + c₀) * Real.sqrt D_t * w₁ +
          c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀) := by
    have h1 : 12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G_fn z) ^ 2) ≤
        12 * ((4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t)) *
          (2 * Λ * (sliceCurvEnergy4 g4 (i + 2) t +
            (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
            c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t)) := by
      have hm_a := mul_le_mul hinv_sqrtV_le hG_l2_le (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg hD_pos.le (Real.sqrt_nonneg _)))
      have hm_b := mul_le_mul_of_nonneg_left hm_a (by norm_num : (0 : ℝ) ≤ 12)
      have hl_assoc : 12 * ((Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G_fn z) ^ 2)) =
          12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G_fn z) ^ 2) := by ring
      rw [hl_assoc] at hm_b
      have hassoc : 12 * (((4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t)) *
          (2 * Λ * (sliceCurvEnergy4 g4 (i + 2) t +
            (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
            c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t))) =
        12 * ((4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t)) *
          (2 * Λ * (sliceCurvEnergy4 g4 (i + 2) t +
            (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
            c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t)) := by ring
      rwa [hassoc] at hm_b
    have hm_dh := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Λ * a))
    have haH2_le1 : (a * H) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg ha_pos.le hH_nn) haH_le1 2
    have hexp : (Λ * a) ^ 2 * (12 * ((4 / Real.sqrt unitClosedBallVol3) * (D_t * Real.sqrt D_t)) *
          (2 * Λ * (sliceCurvEnergy4 g4 (i + 2) t +
            (c₁ + c₀) * H * sliceCurvEnergy4 g4 (i + 1) t +
            c₀ ^ 2 * H ^ 2 * sliceCurvEnergy4 g4 i t))) =
        96 * K_v * Λ ^ 3 *
          ((a ^ 2 * (D_t * Real.sqrt D_t)) * w₂ +
            (c₁ + c₀) * (a * H) * (a * (D_t * Real.sqrt D_t)) * w₁ +
            c₀ ^ 2 * (a * H) ^ 2 * (D_t * Real.sqrt D_t) * w₀) := by
      dsimp only [K_v, w₀, w₁, w₂]; ring
    rw [hexp, ha2_D32, ha_D32] at hm_dh
    have hm_w1 : (c₁ + c₀) * (a * H) * Real.sqrt D_t * w₁ ≤
        (c₁ + c₀) * Real.sqrt D_t * w₁ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haH_le1 (add_nonneg hc₁_nn hc₀_nn))
        (mul_nonneg (Real.sqrt_nonneg D_t) hw₁_nn)
      linarith
    have hm_w0 : c₀ ^ 2 * (a * H) ^ 2 * (D_t * Real.sqrt D_t) * w₀ ≤
        c₀ ^ 2 * (D_t * Real.sqrt D_t) * w₀ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haH2_le1 (sq_nonneg c₀))
        (mul_nonneg (mul_nonneg hD_pos.le (Real.sqrt_nonneg D_t)) hw₀_nn)
      linarith
    have hfac_nn : 0 ≤ 96 * K_v * Λ ^ 3 := by positivity
    exact le_trans hm_dh (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hm_w1) hm_w0) hfac_nn)
  exact le_trans hcomb_dh (le_trans (add_le_add (add_le_add hT0 hT1) hT2)
    (sobolevCurvConst4_poly_le hΛ i hD_pos hw₀_nn hw₁_nn hw₂_nn))

/-! ### 3. Unified Weighted Deformation Power Integrals and Linear Integral Grönwall -/

lemma one_add_mul_sqrt_le_four_mul_one_add_sq {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.sqrt (1 + x) ≤ 4 * (1 + x ^ 2) := by
  have h1x_nn : 0 ≤ 1 + x := by linarith
  have hrhs_nn : 0 ≤ 4 * (1 + x ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  have hlhs_eq : (1 + x) * Real.sqrt (1 + x) = Real.sqrt ((1 + x) ^ 3) := by
    have hcube : (1 + x) ^ 3 = (1 + x) ^ 2 * (1 + x) := by ring
    rw [hcube, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1x_nn]
  rw [hlhs_eq]
  refine Real.sqrt_le_sqrt ?_
  have hid : (4 * (1 + x ^ 2)) ^ 2 - (1 + x) ^ 3 =
      ((x - 3 / 2) ^ 2 + 51 / 4) + x ^ 2 * ((4 * x - 1 / 8) ^ 2 + 1791 / 64) := by ring
  have hnn : 0 ≤ ((x - 3 / 2) ^ 2 + 51 / 4) + x ^ 2 * ((4 * x - 1 / 8) ^ 2 + 1791 / 64) := by
    positivity
  linarith

/-- Conversion of the three Sobolev scale weights `(D * √D, √D, (√D)⁻¹)` (`D = τ⁻¹ + H`, `τ > 0`,
`H ≥ 0`) into powers `τ^{-3/2}`, `τ^{-1/2}`, `τ^{1/2}` multiplied by `4 * (1 + τ² H²)`. -/
lemma sobolev_scale_terms_le {τ H : ℝ} (hτ : 0 < τ) (hH : 0 ≤ H) :
    let D := τ⁻¹ + H
    D * Real.sqrt D ≤ 4 * (1 + τ ^ 2 * H ^ 2) * τ ^ (-(3 : ℝ) / 2) ∧
    Real.sqrt D ≤ 4 * (1 + τ ^ 2 * H ^ 2) * τ ^ (-(1 : ℝ) / 2) ∧
    (Real.sqrt D)⁻¹ ≤ τ ^ ((1 : ℝ) / 2) ∧
    (Real.sqrt D)⁻¹ ≤ 4 * (1 + τ ^ 2 * H ^ 2) * τ ^ ((1 : ℝ) / 2) := by
  intro D
  have hτH_nn : 0 ≤ τ * H := mul_nonneg hτ.le hH
  have hD_eq : D = τ⁻¹ * (1 + τ * H) := by
    dsimp [D]; field_simp [hτ.ne']
  have hrt_inv : Real.sqrt (τ⁻¹) = τ ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le, neg_div]
  have hinv_32 : τ⁻¹ * Real.sqrt (τ⁻¹) = τ ^ (-(3 : ℝ) / 2) := by
    rw [hrt_inv, ← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
    congr 1; norm_num
  have h4_bound : (1 + τ * H) * Real.sqrt (1 + τ * H) ≤ 4 * (1 + τ ^ 2 * H ^ 2) := by
    simpa [mul_pow] using one_add_mul_sqrt_le_four_mul_one_add_sq hτH_nn
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD32_eq : D * Real.sqrt D =
        (τ⁻¹ * Real.sqrt (τ⁻¹)) * ((1 + τ * H) * Real.sqrt (1 + τ * H)) := by
      rw [hD_eq, Real.sqrt_mul (inv_nonneg.mpr hτ.le)]
      ring
    rw [hD32_eq, hinv_32, mul_comm (τ ^ (-(3 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_right h4_bound (Real.rpow_nonneg hτ.le _)
  · have hD12_eq : Real.sqrt D = τ ^ (-(1 : ℝ) / 2) * Real.sqrt (1 + τ * H) := by
      rw [hD_eq, Real.sqrt_mul (inv_nonneg.mpr hτ.le), hrt_inv]
    have hrt_le : Real.sqrt (1 + τ * H) ≤ (1 + τ * H) * Real.sqrt (1 + τ * H) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
    rw [hD12_eq, mul_comm (τ ^ (-(1 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_right (le_trans hrt_le h4_bound) (Real.rpow_nonneg hτ.le _)
  · have hD_ge : τ⁻¹ ≤ D := by dsimp [D]; linarith
    have hinv_le : (Real.sqrt D)⁻¹ ≤ (Real.sqrt (τ⁻¹))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (inv_pos.mpr hτ)) (Real.sqrt_le_sqrt hD_ge)
    have hsim : (Real.sqrt (τ⁻¹))⁻¹ = τ ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow]
    rwa [hsim] at hinv_le
  · have hD_ge : τ⁻¹ ≤ D := by dsimp [D]; linarith
    have hinv_le : (Real.sqrt D)⁻¹ ≤ (Real.sqrt (τ⁻¹))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (inv_pos.mpr hτ)) (Real.sqrt_le_sqrt hD_ge)
    have hsim : (Real.sqrt (τ⁻¹))⁻¹ = τ ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow]
    rw [hsim] at hinv_le
    have h1_le_4 : (1 : ℝ) ≤ 4 * (1 + τ ^ 2 * H ^ 2) := by
      have hsq_nn : 0 ≤ τ ^ 2 * H ^ 2 := by positivity
      linarith
    calc (Real.sqrt D)⁻¹ ≤ 1 * τ ^ ((1 : ℝ) / 2) := by simpa using hinv_le
      _ ≤ 4 * (1 + τ ^ 2 * H ^ 2) * τ ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1_le_4 (Real.rpow_nonneg hτ.le _)

/-- 1D continuous linear integral Grönwall inequality with constant source `M₀`:
if `z(t) ≤ M₀ + ∫_a^t α(s) z(s) ds` on `[a, b]` (`a ≤ b`, `α ≥ 0`), then
`z(b) ≤ exp(∫_a^b α(s) ds) * M₀`. -/
lemma integral_gronwall_const_le {a b M₀ : ℝ} (hab : a ≤ b) {z α : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc a b)) (hα_cont : ContinuousOn α (Icc a b))
    (hα_nn : ∀ s ∈ Icc a b, 0 ≤ α s)
    (hbound : ∀ t ∈ Icc a b, z t ≤ M₀ + ∫ s in a..t, α s * z s) :
    z b ≤ Real.exp (∫ s in a..b, α s) * M₀ := by
  let clampI : ℝ → ℝ := fun s => max a (min s b)
  have hclamp_cont : Continuous clampI := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s : ℝ, clampI s ∈ Icc a b := fun s =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_id : ∀ s ∈ Icc a b, clampI s = s := fun s hs => by
    dsimp [clampI]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let z_ext : ℝ → ℝ := fun s => z (clampI s)
  let α_ext : ℝ → ℝ := fun s => α (clampI s)
  have hz_ext_c : Continuous z_ext := hz_cont.comp_continuous hclamp_cont hclamp_mem
  have hα_ext_c : Continuous α_ext := hα_cont.comp_continuous hclamp_cont hclamp_mem
  let I_α : ℝ → ℝ := fun t => ∫ s in a..t, α_ext s
  let I_az : ℝ → ℝ := fun t => M₀ + ∫ s in a..t, α_ext s * z_ext s
  have hIα_deriv : ∀ t : ℝ, HasDerivAt I_α (α_ext t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hα_ext_c.intervalIntegrable a t)
      (hα_ext_c.stronglyMeasurableAtFilter volume (nhds t)) hα_ext_c.continuousAt
  have hIaz_deriv : ∀ t : ℝ, HasDerivAt I_az (α_ext t * z_ext t) t := fun t => by
    have hc_prod : Continuous (fun s => α_ext s * z_ext s) := hα_ext_c.mul hz_ext_c
    exact (intervalIntegral.integral_hasDerivAt_right (hc_prod.intervalIntegrable a t)
      (hc_prod.stronglyMeasurableAtFilter volume (nhds t)) hc_prod.continuousAt).const_add M₀
  let U : ℝ → ℝ := fun t => Real.exp (- I_α t) * I_az t
  have hU_deriv : ∀ t : ℝ,
      HasDerivAt U (Real.exp (- I_α t) * (α_ext t * (z_ext t - I_az t))) t := fun t => by
    have hexp_d : HasDerivAt (fun u => Real.exp (- I_α u))
        (Real.exp (- I_α t) * (- α_ext t)) t := ((hIα_deriv t).neg).exp
    convert hexp_d.mul (hIaz_deriv t) using 1
    ring
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU_deriv t).continuousAt
  have hU_anti : AntitoneOn U (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => Real.exp (- I_α t) * (α_ext t * (z_ext t - I_az t)))
      (convex_Icc a b) hU_cont.continuousOn
      (by rw [interior_Icc]; exact fun t _ => (hU_deriv t).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    have hcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have hz_le_I : z_ext t ≤ I_az t := by
      dsimp [z_ext, I_az]
      rw [hclamp_id t hcc]
      have heq : (∫ s in a..t, α_ext s * z_ext s) = ∫ s in a..t, α s * z s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hcc.1] at hs
        have hs_cc : s ∈ Icc a b := ⟨hs.1, le_trans hs.2 hcc.2⟩
        dsimp [α_ext, z_ext]; rw [hclamp_id s hs_cc]
      rw [heq]
      exact hbound t hcc
    have hα_t_nn : 0 ≤ α_ext t := by
      dsimp [α_ext]; rw [hclamp_id t hcc]; exact hα_nn t hcc
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hα_t_nn (sub_nonpos.mpr hz_le_I))
  have hUb_le : U b ≤ U a := hU_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hUa_eq : U a = M₀ := by
    dsimp [U, I_α, I_az]
    rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
        neg_zero, Real.exp_zero, one_mul, add_zero]
  rw [hUa_eq] at hUb_le
  have hzb_le_I : z b ≤ I_az b := by
    have hb_cc : b ∈ Icc a b := ⟨hab, le_rfl⟩
    dsimp [I_az]
    have heq : (∫ s in a..b, α_ext s * z_ext s) = ∫ s in a..b, α s * z s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hab] at hs
      dsimp [α_ext, z_ext]; rw [hclamp_id s hs]
    rw [heq]
    exact hbound b hb_cc
  have hIα_b_eq : I_α b = ∫ s in a..b, α s := by
    dsimp [I_α]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab] at hs
    dsimp [α_ext]; rw [hclamp_id s hs]
  have hm := mul_le_mul_of_nonneg_left hUb_le (Real.exp_pos (I_α b)).le
  have hcancel : Real.exp (I_α b) * U b = I_az b := by
    dsimp [U]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel, hIα_b_eq] at hm
  exact le_trans hzb_le_I hm

/-- Pure negative-time power integral bound on `[-R, t]` (`0 < R`, `-R ≤ t < 0`) whenever
`|β + 1| ≥ 1 / 100`:
`∫ s in (-R)..t, (-s) ^ β ≤ 100 * (max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1))`. -/
lemma neg_time_rpow_integral_le {R t β : ℝ} (hR : 0 < R) (ht₁ : -R ≤ t) (ht₂ : t < 0)
    (hβ : (1 : ℝ) / 100 ≤ |β + 1|) :
    (∫ s in (-R)..t, (-s) ^ β) ≤
      100 * (max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1)) := by
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hβ1_ne : β + 1 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hβ; norm_num at hβ
  have hcont : ContinuousOn (fun s : ℝ => (-s) ^ β) (Icc (-R) t) := by
    refine (continuousOn_id.neg).rpow_const fun s hs => Or.inl ?_
    exact ne_of_gt (by dsimp; linarith [hs.2])
  have hftc : (∫ s in (-R)..t, (-s) ^ β) =
      ((-(-R)) ^ (β + 1) - (-t) ^ (β + 1)) / (β + 1) := by
    let F : ℝ → ℝ := fun s => -((-s) ^ (β + 1)) / (β + 1)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (fun s hs => ?_) ((hcont.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable)
    · dsimp [F] at h1
      rw [h1]
      ring
    · rw [Set.uIcc_of_le ht₁] at hs
      have hs_pos : 0 < -s := by linarith [hs.2]
      have hd_neg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) s := (hasDerivAt_id s).neg
      have hd_rp := hd_neg.rpow_const (p := β + 1) (Or.inl hs_pos.ne')
      have hd_F := (hd_rp.neg).div_const (β + 1)
      dsimp only [F]
      convert hd_F using 1
      rw [add_sub_cancel_right]
      field_simp [hβ1_ne]
  rw [neg_neg] at hftc
  rw [hftc]
  rcases le_or_gt (β + 1) 0 with hle | hgt
  · have habs : -(β + 1) = |β + 1| := (abs_of_nonpos hle).symm
    have hden_ge : (1 : ℝ) / 100 ≤ -(β + 1) := by linarith
    have hden_pos : 0 < -(β + 1) := lt_of_lt_of_le (by norm_num) hden_ge
    have hrew : (R ^ (β + 1) - (-t) ^ (β + 1)) / (β + 1) =
        ((-t) ^ (β + 1) - R ^ (β + 1)) / (-(β + 1)) := by
      have hne2 : -(β + 1) ≠ 0 := hden_pos.ne'
      field_simp [hβ1_ne, hne2]; ring
    rw [hrew, max_eq_right hle, min_eq_right hle, Real.rpow_zero, mul_one]
    have hR_nn : 0 ≤ R ^ (β + 1) := Real.rpow_nonneg hR.le _
    calc ((-t) ^ (β + 1) - R ^ (β + 1)) / (-(β + 1))
        ≤ (-t) ^ (β + 1) / (-(β + 1)) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
      _ ≤ (-t) ^ (β + 1) / ((1 : ℝ) / 100) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hτ_pos.le _) (by norm_num) hden_ge
      _ = 100 * (-t) ^ (β + 1) := by ring
  · have hden_ge : (1 : ℝ) / 100 ≤ β + 1 := by rwa [abs_of_pos hgt] at hβ
    rw [max_eq_left hgt.le, min_eq_left hgt.le, Real.rpow_zero, mul_one]
    have hτ_nn : 0 ≤ (-t) ^ (β + 1) := Real.rpow_nonneg hτ_pos.le _
    have hR_le_max : R ^ (β + 1) ≤ (max R 1) ^ (β + 1) :=
      Real.rpow_le_rpow hR.le (le_max_left R 1) hgt.le
    calc (R ^ (β + 1) - (-t) ^ (β + 1)) / (β + 1)
        ≤ R ^ (β + 1) / (β + 1) := div_le_div_of_nonneg_right (by linarith) hgt.le
      _ ≤ R ^ (β + 1) / ((1 : ℝ) / 100) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hR.le _) (by norm_num) hden_ge
      _ = 100 * R ^ (β + 1) := by ring
      _ ≤ 100 * (max R 1) ^ (β + 1) := mul_le_mul_of_nonneg_left hR_le_max (by norm_num)

/-- **Unified Weighted Deformation Power Integral Bound**:
Under the Stage-I logarithmic second-moment bound `∫_r^R v H(-v)² dv ≤ C_sol + ε_low² log(R / r)`
(`1 ≤ C_sol`, `0 < ε_low ≤ δ ≤ 1`), for every exponent `β : ℝ` with `|β + 1| ≥ 1 / 100` and every
`t ∈ [-R, 0)`,
`∫_{-R}^t (1 + (-s)² H(s)²) (-s)^β ds
  ≤ (102 + C_sol) * (max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ)`. -/
lemma weighted_deformSq_power_integral_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ δ ε_low C_sol : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ δ) (_hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    {β t : ℝ} (hβ : (1 : ℝ) / 100 ≤ |β + 1|) (ht₁ : -R ≤ t) (ht₂ : t < 0) :
    (∫ s in (-R)..t, (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β) ≤
      (102 + C_sol) * (max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ) := by
  let H := windowDeformationMax4 dev Φ
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hτ_le_R : -t ≤ R := by linarith
  obtain ⟨hH_c_full, _, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos hτ_le_R
  have hI_sub : Icc (-R) t ⊆ Icc (-R) (-(-t)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hH_c : ContinuousOn H (Icc (-R) t) := hH_c_full.mono hI_sub
  have hrp_c : ContinuousOn (fun s : ℝ => (-s) ^ β) (Icc (-R) t) :=
    (continuousOn_id.neg).rpow_const fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))
  have hi_1 : IntervalIntegrable (fun s : ℝ => (-s) ^ β) volume (-R) t :=
    (hrp_c.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable
  have hi_2 : IntervalIntegrable (fun s : ℝ => (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β) volume (-R) t :=
    ((((continuousOn_id.neg.pow 2).mul (hH_c.pow 2)).mul hrp_c).mono
      (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable
  have hsplit :
      (∫ s in (-R)..t, (1 + (-s) ^ 2 * (H s) ^ 2) * (-s) ^ β) =
        (∫ s in (-R)..t, (-s) ^ β) + ∫ s in (-R)..t, (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β := by
    have hfn : (fun s : ℝ => (1 + (-s) ^ 2 * (H s) ^ 2) * (-s) ^ β) =
        fun s : ℝ => (-s) ^ β + (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β := by ext s; ring
    rw [hfn, intervalIntegral.integral_add hi_1 hi_2]
  rw [hsplit]
  have hpart1 := neg_time_rpow_integral_le hR ht₁ ht₂ hβ
  have hmom_s : (∫ s in (-R)..t, (-s) * (H s) ^ 2) ≤ (C_sol + 1) * (R / (-t)) ^ δ := by
    have hchg : (∫ s in (-R)..t, (-s) * (H s) ^ 2) = ∫ v in (-t)..R, v * (H (-v)) ^ 2 := by
      have hc := intervalIntegral.integral_comp_neg (a := -R) (b := t)
        (fun v : ℝ => v * (H (-v)) ^ 2)
      simp only [neg_neg] at hc
      exact hc
    rw [hchg]
    have hm := hmom (-t) hτ_pos hτ_le_R
    have hrat_ge1 : 1 ≤ R / (-t) := (one_le_div hτ_pos).mpr hτ_le_R
    have hrat_pos : 0 < R / (-t) := div_pos hR hτ_pos
    have hlog_nn : 0 ≤ Real.log (R / (-t)) := Real.log_nonneg hrat_ge1
    have hrpow_ge1 : 1 ≤ (R / (-t)) ^ δ := Real.one_le_rpow hrat_ge1 hδ0.le
    have hε2_le_δ : ε_low ^ 2 ≤ δ := by
      calc ε_low ^ 2 = ε_low * ε_low := sq ε_low
        _ ≤ δ * 1 := mul_le_mul hε_le_δ (le_trans hε_le_δ hδ1) hε0.le hδ0.le
        _ = δ := mul_one δ
    have hlog_le_rpow : δ * Real.log (R / (-t)) ≤ (R / (-t)) ^ δ := by
      rw [Real.rpow_def_of_pos hrat_pos, mul_comm (Real.log _)]
      exact le_trans (by linarith) (Real.add_one_le_exp (δ * Real.log (R / (-t))))
    have hm2 : ε_low ^ 2 * Real.log (R / (-t)) ≤ (R / (-t)) ^ δ :=
      le_trans (mul_le_mul_of_nonneg_right hε2_le_δ hlog_nn) hlog_le_rpow
    have hm3 : C_sol ≤ C_sol * (R / (-t)) ^ δ :=
      le_mul_of_one_le_right (by linarith) hrpow_ge1
    linarith
  let W_fac : ℝ := (max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1))
  have hW_nn : 0 ≤ W_fac :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hτ_pos.le _)
  have hpw_s : ∀ s ∈ Icc (-R) t,
      (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β ≤ W_fac * ((-s) * (H s) ^ 2) := by
    intro s hs
    have hs_pos : 0 < -s := by linarith [hs.2]
    have hs_ge_τ : -t ≤ -s := neg_le_neg hs.2
    have hs_le_R : -s ≤ R := neg_le.mp hs.1
    have hrew : (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β = (-s) ^ (β + 1) * ((-s) * (H s) ^ 2) := by
      have hp : (-s) ^ (β + 1) = (-s) ^ β * (-s) := by
        rw [Real.rpow_add hs_pos, Real.rpow_one]
      rw [hp]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hs_pos.le (sq_nonneg _))
    dsimp [W_fac]
    rcases le_or_gt (β + 1) 0 with hle | hgt
    · rw [max_eq_right hle, min_eq_right hle, Real.rpow_zero, one_mul]
      exact Real.rpow_le_rpow_of_nonpos hτ_pos hs_ge_τ hle
    · rw [max_eq_left hgt.le, min_eq_left hgt.le, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow hs_pos.le (le_trans hs_le_R (le_max_left R 1)) hgt.le
  have hi_mom_s : IntervalIntegrable (fun s : ℝ => W_fac * ((-s) * (H s) ^ 2)) volume (-R) t :=
    ((continuousOn_const.mul (continuousOn_id.neg.mul (hH_c.pow 2))).mono
      (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable
  have hpart2_raw := intervalIntegral.integral_mono_on ht₁ hi_2 hi_mom_s hpw_s
  rw [intervalIntegral.integral_const_mul] at hpart2_raw
  have hpart2 := le_trans hpart2_raw (mul_le_mul_of_nonneg_left hmom_s hW_nn)
  have hrat_ge1 : 1 ≤ R / (-t) := (one_le_div hτ_pos).mpr hτ_le_R
  have hrpow_ge1 : 1 ≤ (R / (-t)) ^ δ := Real.one_le_rpow hrat_ge1 hδ0.le
  have hpart1' : 100 * W_fac ≤ 100 * W_fac * (R / (-t)) ^ δ :=
    le_mul_of_one_le_right (mul_nonneg (by norm_num) hW_nn) hrpow_ge1
  have hRδ_le : R ^ δ ≤ (max R 1) ^ (1 : ℝ) := by
    calc R ^ δ ≤ (max R 1) ^ δ := Real.rpow_le_rpow hR.le (le_max_left R 1) hδ0.le
      _ ≤ (max R 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right R 1) hδ1
  have hW_rpow : W_fac * (R / (-t)) ^ δ ≤
      (max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ) := by
    dsimp [W_fac]
    rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
    have hm := mul_le_mul_of_nonneg_left hRδ_le
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ max R 1) (max (β + 1) 0))
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_right R 1))] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm
      (mul_nonneg (Real.rpow_nonneg hτ_pos.le (min 0 (β + 1))) (Real.rpow_nonneg hτ_pos.le (-δ)))
    have hrw1 : ((max R 1) ^ (max (β + 1) 0) * R ^ δ) *
        ((-t) ^ (min 0 (β + 1)) * (-t) ^ (-δ)) =
        ((max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1))) *
          (R ^ δ * (-t) ^ (-δ)) := by ring
    have hrw2 : (max R 1) ^ (max (β + 1) 0 + 1) *
        ((-t) ^ (min 0 (β + 1)) * (-t) ^ (-δ)) =
        (max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ) := by
      rw [← Real.rpow_add hτ_pos, sub_eq_add_neg]
    rw [hrw1, hrw2] at hm2
    exact hm2
  have htot1 : (∫ s in (-R)..t, (-s) ^ β) +
        (∫ s in (-R)..t, (-s) ^ 2 * (H s) ^ 2 * (-s) ^ β) ≤
      (102 + C_sol) * (W_fac * (R / (-t)) ^ δ) := by
    have h1 : 100 * (max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1)) = 100 * W_fac := by
      dsimp [W_fac]; ring
    rw [h1] at hpart1
    have h2 : 100 * W_fac * (R / (-t)) ^ δ + W_fac * ((C_sol + 1) * (R / (-t)) ^ δ) =
        (101 + C_sol) * (W_fac * (R / (-t)) ^ δ) := by ring
    have h3 : (101 + C_sol) * (W_fac * (R / (-t)) ^ δ) ≤
        (102 + C_sol) * (W_fac * (R / (-t)) ^ δ) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg hW_nn (Real.rpow_nonneg (div_nonneg hR.le hτ_pos.le) _))
    linarith [hpart1, hpart1', hpart2, h2, h3]
  have htot2 := mul_le_mul_of_nonneg_left hW_rpow (by linarith : 0 ≤ 102 + C_sol)
  have hrw_end : (102 + C_sol) * ((max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ)) =
      (102 + C_sol) * (max R 1) ^ (max (β + 1) 0 + 1) * (-t) ^ (min 0 (β + 1) - δ) := by ring
  rw [hrw_end] at htot2
  exact le_trans htot1 htot2

/-! ### 4. Backward `T`-Curve Outflow Invariance and Rank-Descent (`sliceCurvMax4_descent_le`) -/

/-- Branch-free radial retraction `(r / max ‖y‖ r) • y` onto `Metric.closedBall (0 : Vec3) r`
(`r > 0`): fixes `Metric.closedBall 0 r`, maps all of `Vec3` into `Metric.closedBall 0 r`, is
jointly continuous in `(r, y)` for `r > 0`, and is `2`-Lipschitz in `y`. -/
def clampVec3 (r : ℝ) (y : Vec3) : Vec3 :=
  (r / max ‖y‖ r) • y

lemma clampVec3_props {r : ℝ} (hr : 0 < r) :
    (∀ y : Vec3, ‖y‖ ≤ r → clampVec3 r y = y) ∧
    (∀ y : Vec3, clampVec3 r y ∈ Metric.closedBall (0 : Vec3) r) ∧
    (∀ y₁ y₂ : Vec3, ‖clampVec3 r y₁ - clampVec3 r y₂‖ ≤ 2 * ‖y₁ - y₂‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    unfold clampVec3
    rw [max_eq_right hy, div_self hr.ne', one_smul]
  · intro y
    unfold clampVec3
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_pos : 0 < max ‖y‖ r := lt_of_lt_of_le hr (le_max_right ‖y‖ r)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hM_pos.le)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    exact mul_le_mul_of_nonneg_left (le_max_left ‖y‖ r) hr.le
  · intro y₁ y₂
    unfold clampVec3
    let M₁ := max ‖y₁‖ r
    let M₂ := max ‖y₂‖ r
    have hM₁_ge : r ≤ M₁ := le_max_right ‖y₁‖ r
    have hM₂_ge : r ≤ M₂ := le_max_right ‖y₂‖ r
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hr hM₁_ge
    have hM₂_pos : 0 < M₂ := lt_of_lt_of_le hr hM₂_ge
    have hdecomp : (r / M₁) • y₁ - (r / M₂) • y₂ =
        (r / M₁) • (y₁ - y₂) + ((r * (M₂ - M₁)) / (M₁ * M₂)) • y₂ := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hM₁_pos.ne', hM₂_pos.ne']
      ring
    have htri := norm_add_le ((r / M₁) • (y₁ - y₂)) (((r * (M₂ - M₁)) / (M₁ * M₂)) • y₂)
    rw [← hdecomp] at htri
    have h1 : ‖(r / M₁) • (y₁ - y₂)‖ ≤ ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hM₁_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hM₁_pos).mpr hM₁_ge)
    have hmax_lip : |M₂ - M₁| ≤ ‖y₁ - y₂‖ := by
      have hsub : |max ‖y₂‖ r - max ‖y₁‖ r| ≤ |‖y₂‖ - ‖y₁‖| := by
        rcases le_total ‖y₂‖ r with h2 | h2 <;> rcases le_total ‖y₁‖ r with h1' | h1'
        · simp [max_eq_right h2, max_eq_right h1']
        · rw [max_eq_right h2, max_eq_left h1', abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_left h2, max_eq_right h1', abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left h2, max_eq_left h1']
      exact le_trans hsub (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le y₁ y₂)
    have h2 : ‖((r * (M₂ - M₁)) / (M₁ * M₂)) • y₂‖ ≤ ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos hr, abs_of_pos (mul_pos hM₁_pos hM₂_pos)]
      have hy₂_le : ‖y₂‖ ≤ M₂ := le_max_left ‖y₂‖ r
      have hr_le : r ≤ M₁ := hM₁_ge
      calc (r * |M₂ - M₁| / (M₁ * M₂)) * ‖y₂‖
          = (r / M₁) * (‖y₂‖ / M₂) * |M₂ - M₁| := by ring
        _ ≤ 1 * 1 * |M₂ - M₁| := by
            refine mul_le_mul (mul_le_mul ((div_le_one hM₁_pos).mpr hr_le)
              ((div_le_one hM₂_pos).mpr hy₂_le) (div_nonneg (norm_nonneg _) hM₂_pos.le) zero_le_one)
              le_rfl (abs_nonneg _) (by norm_num)
        _ = |M₂ - M₁| := by ring
        _ ≤ ‖y₁ - y₂‖ := hmax_lip
    change ‖(r / M₁) • y₁ - (r / M₂) • y₂‖ ≤ 2 * ‖y₁ - y₂‖
    linarith

/-- Differentiability of `s ↦ ‖x s‖` at `s₀` when `x s₀ ≠ 0` and `HasDerivAt x v s₀`:
`HasDerivAt (fun s => ‖x s‖) (∑ i : Fin 3, (x s₀ i / ‖x s₀‖) * v i) s₀`. -/
lemma hasDerivAt_norm_vec3 {x : ℝ → Vec3} {v : Vec3} {s₀ : ℝ}
    (hx_ne : x s₀ ≠ 0) (hd : HasDerivAt x v s₀) :
    HasDerivAt (fun s => ‖x s‖) (∑ i : Fin 3, (x s₀ i / ‖x s₀‖) * v i) s₀ := by
  have hpos : 0 < ‖x s₀‖ := norm_pos_iff.mpr hx_ne
  have heq : (fun s : ℝ => ‖x s‖) = fun s : ℝ => Real.sqrt (∑ i : Fin 3, (x s i) ^ 2) := by
    ext s
    have hsq : ‖x s‖ ^ 2 = ∑ i : Fin 3, (x s i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  have hd_sum : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, (x s i) ^ 2)
      (∑ i : Fin 3, 2 * x s₀ i * v i) s₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hproj : HasDerivAt (fun s : ℝ => x s i) (v i) s₀ :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s₀ hd
    convert hproj.pow 2 using 1
    ring
  have hsum_eq : ∑ i : Fin 3, (x s₀ i) ^ 2 = ‖x s₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_ne : (∑ i : Fin 3, (x s₀ i) ^ 2) ≠ 0 := by
    rw [hsum_eq]; exact pow_ne_zero 2 hpos.ne'
  have hd_rt := hd_sum.sqrt hsum_ne
  convert hd_rt using 1
  rw [hsum_eq, Real.sqrt_sq hpos.le, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hpos.ne']

/-- **Existence and Outflow Invariance of Backward `-admShiftVec4` Curves in `shrinkingCone4 R`**:
For any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`), `t₀ ∈ [-R, 0)`, and
`x₀ ∈ Metric.closedBall (0 : Vec3) (-t₀)`, there exists a continuous curve `x : ℝ → Vec3` on
`[-R, t₀]` with `x t₀ = x₀` such that for all `s ∈ [-R, t₀]`, `‖x s‖ ≤ -s` (so
`mkSpacetimePt4 s (x s) ∈ shrinkingCone4 R`) and
`HasDerivWithinAt x (- admShiftVec4 g4 (mkSpacetimePt4 s (x s))) (Icc (-R) t₀) s`. -/
lemma exists_backward_shift_curve_in_cone4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (_hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (-R) (0 : ℝ))
    {x₀ : Vec3} (hx₀ : x₀ ∈ Metric.closedBall (0 : Vec3) (-t₀)) :
    let g4 := dev.pullbackMetric Φ
    ∃ x : ℝ → Vec3,
      x t₀ = x₀ ∧
      ContinuousOn x (Icc (-R) t₀) ∧
      (∀ s ∈ Icc (-R) t₀, x s ∈ Metric.closedBall (0 : Vec3) (-s)) ∧
      (∀ s ∈ Icc (-R) t₀,
        HasDerivWithinAt x (- admShiftVec4 g4 (mkSpacetimePt4 s (x s))) (Icc (-R) t₀) s) := by
  intro g4
  have hτ₀_pos : 0 < -t₀ := neg_pos.mpr ht₀.2
  obtain ⟨hU_adm, hcone_sub, _, _, _, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hβ_comp_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admShiftVec4 g4 p i) (windowAdmOpen4 W) := fun i =>
    ((contDiffOn_adm_fields4 W.chart.open_target
      (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target)
      (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.1 i).mono
      (fun x hx => ⟨hx.1, hx.2.det_pos⟩)
  let emb : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 p.2
  have hemb_cd : ContDiff ℝ (⊤ : ℕ∞) emb := by
    have hfn : emb = fun p : ℝ × Vec3 =>
        p.1 • basisE4 0 + ∑ i : Fin 3, (p.2 i) • basisE4 (spatialIdx4 i) := by
      ext p μ
      rw [show emb p = mkSpacetimePt4 p.1 p.2 from rfl, mkSpacetimePt4_eq_basis_sum]
    rw [hfn]
    refine (contDiff_fst.smul contDiff_const).add (ContDiff.sum fun i _ => ?_)
    exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul contDiff_const)
  let U_pre : Set (ℝ × Vec3) := emb ⁻¹' (windowAdmOpen4 W)
  have hU_pre_open : IsOpen U_pre := hU_adm.preimage hemb_cd.continuous
  let S_trunc : Set (ℝ × Vec3) :=
    (Icc (-R) t₀ ×ˢ Metric.closedBall (0 : Vec3) R) ∩ {p : ℝ × Vec3 | ‖p.2‖ + p.1 ≤ 0}
  have hS_cpt : IsCompact S_trunc := by
    refine ((isCompact_Icc : IsCompact (Icc (-R) t₀)).prod
      (isCompact_closedBall (0 : Vec3) R)).inter_right ?_
    exact isClosed_le ((continuous_norm.comp continuous_snd).add continuous_fst) continuous_const
  have hS_sub : S_trunc ⊆ U_pre := by
    rintro ⟨s, y⟩ ⟨⟨hs, _⟩, hnorm⟩
    change ‖y‖ + s ≤ 0 at hnorm
    have hs_lt0 : s < 0 := lt_of_le_of_lt hs.2 ht₀.2
    exact hcone_sub ⟨by simpa [emb] using hs.1, by simpa [emb] using hs_lt0,
      by simp only [emb, spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero]; linarith⟩
  obtain ⟨δ_th, hδ_th_pos, hth_sub⟩ := hS_cpt.exists_thickening_subset_open hU_pre_open hS_sub
  let ρ_c : ℝ := min (δ_th / 3) ((-t₀) / 2)
  have hρ_pos : 0 < ρ_c := lt_min (by positivity) (half_pos hτ₀_pos)
  have hρ_lt_δ : 2 * ρ_c < δ_th := by
    have h1 : ρ_c ≤ δ_th / 3 := min_le_left _ _
    linarith
  have hcollar_in_U : ∀ s ∈ Icc (-R) t₀, ∀ y : Vec3, ‖y‖ ≤ -s + 2 * ρ_c → (s, y) ∈ U_pre := by
    intro s hs y hy
    have hs_pos : 0 < -s := by linarith [hs.2]
    let y_p : Vec3 := clampVec3 (-s) y
    have hyp_mem_B := (clampVec3_props hs_pos).2.1 y
    have hyp_norm : ‖y_p‖ ≤ -s := by simpa [Metric.mem_closedBall] using hyp_mem_B
    have hyp_S : (s, y_p) ∈ S_trunc := by
      refine ⟨⟨hs, ?_⟩, show ‖y_p‖ + s ≤ 0 by linarith⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hs.1, hR]
    have hdist_lt : dist (s, y) (s, y_p) < δ_th := by
      have hd_eq : dist (s, y) (s, y_p) = ‖y - y_p‖ := by
        simp [dist_eq_norm]
      rw [hd_eq]
      by_cases hle : ‖y‖ ≤ -s
      · dsimp only [y_p]; rw [(clampVec3_props hs_pos).1 y hle, sub_self, norm_zero]; exact hδ_th_pos
      · have hgt : -s < ‖y‖ := lt_of_not_ge hle
        have hy_pos : 0 < ‖y‖ := lt_trans hs_pos hgt
        have hdiff : y - y_p = ((‖y‖ - (-s)) / ‖y‖) • y := by
          dsimp [y_p, clampVec3]
          rw [max_eq_left hgt.le]
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hy_pos.ne']
        rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hy_pos.le),
            div_mul_cancel₀ _ hy_pos.ne']
        linarith
    exact hth_sub (Metric.mem_thickening_iff.mpr ⟨(s, y_p), hyp_S, hdist_lt⟩)
  let basis3 : Fin 3 → Vec3 := fun i =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if j = i then 1 else 0)
  let β_vec : ℝ × Vec3 → Vec3 := fun p =>
    - ∑ i : Fin 3, (admShiftVec4 g4 (emb p) i) • basis3 i
  have hβ_vec_eq : ∀ p : ℝ × Vec3, β_vec p = - admShiftVec4 g4 (emb p) := by
    intro p
    ext j
    simp [β_vec, basis3, PiLp.neg_apply, smul_eq_mul]
  have hβ_cd : ContDiffOn ℝ 1 β_vec U_pre := by
    refine (ContDiffOn.sum fun i _ => ?_).neg
    have hc_i : ContDiffOn ℝ 1 (fun p : ℝ × Vec3 => admShiftVec4 g4 (emb p) i) U_pre :=
      (((hβ_comp_cd i).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (hemb_cd.of_le (by simp)).contDiffOn (fun p hp => hp))
    exact hc_i.smul contDiffOn_const
  let K_col : Set (ℝ × Vec3) :=
    (Icc (-R) t₀ ×ˢ Metric.closedBall (0 : Vec3) (R + ρ_c)) ∩
      {p : ℝ × Vec3 | ‖p.2‖ + p.1 ≤ ρ_c}
  have hK_col_cpt : IsCompact K_col := by
    refine ((isCompact_Icc : IsCompact (Icc (-R) t₀)).prod
      (isCompact_closedBall (0 : Vec3) (R + ρ_c))).inter_right ?_
    exact isClosed_le ((continuous_norm.comp continuous_snd).add continuous_fst) continuous_const
  have hK_mem : ∀ s ∈ Icc (-R) t₀, ∀ y : Vec3, ‖y‖ ≤ -s + ρ_c → (s, y) ∈ K_col := by
    intro s hs y hy
    refine ⟨⟨hs, ?_⟩, show ‖y‖ + s ≤ ρ_c by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hs.1, hR, hρ_pos]
  have hK_sub_U : K_col ⊆ U_pre := by
    rintro ⟨s, y⟩ ⟨⟨hs, _⟩, hnorm⟩
    change ‖y‖ + s ≤ ρ_c at hnorm
    exact hcollar_in_U s hs y (by linarith)
  obtain ⟨M_β0, hM_β0⟩ := hK_col_cpt.exists_bound_of_continuousOn
    (hβ_cd.continuousOn.mono hK_sub_U)
  let L_val : ℝ := max M_β0 1
  have hL_pos : 0 < L_val := lt_of_lt_of_le zero_lt_one (le_max_right M_β0 1)
  have hfderiv_y_c : ContinuousOn
      (fun p : ℝ × Vec3 => fderiv ℝ (fun y : Vec3 => β_vec (p.1, y)) p.2) K_col := by
    have hfd_p : ContinuousOn (fderiv ℝ β_vec) K_col :=
      (hβ_cd.continuousOn_fderiv_of_isOpen hU_pre_open le_rfl).mono hK_sub_U
    let inr3 : Vec3 →L[ℝ] ℝ × Vec3 := (0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3)
    have h_eq : ∀ p ∈ K_col,
        fderiv ℝ (fun y : Vec3 => β_vec (p.1, y)) p.2 =
          (fderiv ℝ β_vec p).comp inr3 := by
      intro p hp
      have hdiff_p : DifferentiableAt ℝ β_vec p :=
        (hβ_cd.contDiffAt (hU_pre_open.mem_nhds (hK_sub_U hp))).differentiableAt one_ne_zero
      have hmap_d : HasFDerivAt (fun y : Vec3 => (p.1, y)) inr3 p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact (hdiff_p.hasFDerivAt.comp p.2 hmap_d).fderiv
    refine ContinuousOn.congr
      (f := fun p => (fderiv ℝ β_vec p).comp inr3) ?_ h_eq
    exact ((ContinuousLinearMap.compL ℝ Vec3 (ℝ × Vec3) Vec3).flip
      inr3).continuous.comp_continuousOn hfd_p
  obtain ⟨K_d0, hK_d0⟩ := hK_col_cpt.exists_bound_of_continuousOn hfderiv_y_c
  let K_lip : ℝ := max K_d0 1
  have hK_lip_pos : 0 < K_lip := lt_of_lt_of_le zero_lt_one (le_max_right K_d0 1)
  have hβ_lip_ball : ∀ s ∈ Icc (-R) t₀,
      ∀ y₁ ∈ Metric.closedBall (0 : Vec3) (-s + ρ_c),
      ∀ y₂ ∈ Metric.closedBall (0 : Vec3) (-s + ρ_c),
        ‖β_vec (s, y₁) - β_vec (s, y₂)‖ ≤ K_lip * ‖y₁ - y₂‖ := by
    intro s hs y₁ hy₁ y₂ hy₂
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun y : Vec3 => β_vec (s, y)) (C := K_lip)
      (s := Metric.closedBall (0 : Vec3) (-s + ρ_c))
      (fun y hy => ?_) (fun y hy => ?_) (convex_closedBall 0 (-s + ρ_c)) hy₂ hy₁
    · have hyn : ‖y‖ ≤ -s + ρ_c := by simpa [Metric.mem_closedBall] using hy
      have hp_U : (s, y) ∈ U_pre := hK_sub_U (hK_mem s hs y hyn)
      have hd_p : DifferentiableAt ℝ β_vec (s, y) :=
        (hβ_cd.contDiffAt (hU_pre_open.mem_nhds hp_U)).differentiableAt one_ne_zero
      exact hd_p.comp y ((differentiableAt_const s).prodMk differentiableAt_id)
    · have hyn : ‖y‖ ≤ -s + ρ_c := by simpa [Metric.mem_closedBall] using hy
      exact le_trans (hK_d0 (s, y) (hK_mem s hs y hyn)) (le_max_left K_d0 1)
  obtain ⟨f_ode, hf_ode_def⟩ :
      ∃ fn : ℝ → Vec3 → Vec3, fn = fun s y => β_vec (s, clampVec3 (-s + ρ_c) y) := ⟨_, rfl⟩
  have hf_ode_apply : ∀ s y, f_ode s y = β_vec (s, clampVec3 (-s + ρ_c) y) :=
    fun s y => by rw [hf_ode_def]
  have hf_ode_cont : ContinuousOn (Function.uncurry f_ode)
      (Icc (-R) t₀ ×ˢ (Set.univ : Set Vec3)) := by
    rw [hf_ode_def]
    have hmap_c : ContinuousOn (fun p : ℝ × Vec3 => (p.1, clampVec3 (-p.1 + ρ_c) p.2))
        (Icc (-R) t₀ ×ˢ (Set.univ : Set Vec3)) := by
      refine continuousOn_fst.prodMk ?_
      unfold clampVec3
      have hr_c : ContinuousOn (fun p : ℝ × Vec3 => -p.1 + ρ_c)
          (Icc (-R) t₀ ×ˢ (Set.univ : Set Vec3)) :=
        (continuousOn_fst.neg).add continuousOn_const
      have hM_c : ContinuousOn (fun p : ℝ × Vec3 => max ‖p.2‖ (-p.1 + ρ_c))
          (Icc (-R) t₀ ×ˢ (Set.univ : Set Vec3)) :=
        continuous_max.comp_continuousOn
          ((continuous_norm.comp continuous_snd).continuousOn.prodMk hr_c)
      refine (hr_c.div hM_c fun p hp => ?_).smul continuousOn_snd
      have hr_pos : 0 < -p.1 + ρ_c := by linarith [hp.1.2]
      exact (lt_of_lt_of_le hr_pos (le_max_right _ _)).ne'
    refine (hβ_cd.continuousOn.mono hK_sub_U).comp hmap_c ?_
    rintro ⟨s, y⟩ ⟨hs, _⟩
    have hr_pos : 0 < -s + ρ_c := by linarith [hs.2]
    have hcl := (clampVec3_props hr_pos).2.1 y
    have hyn : ‖clampVec3 (-s + ρ_c) y‖ ≤ -s + ρ_c := by simpa [Metric.mem_closedBall] using hcl
    exact hK_mem s hs _ hyn
  have hf_ode_norm : ∀ s ∈ Icc (-R) t₀, ∀ y : Vec3, ‖f_ode s y‖ ≤ L_val := by
    intro s hs y
    rw [hf_ode_apply]
    have hr_pos : 0 < -s + ρ_c := by linarith [hs.2]
    have hcl := (clampVec3_props hr_pos).2.1 y
    have hyn : ‖clampVec3 (-s + ρ_c) y‖ ≤ -s + ρ_c := by simpa [Metric.mem_closedBall] using hcl
    exact le_trans (hM_β0 (s, clampVec3 (-s + ρ_c) y) (hK_mem s hs _ hyn)) (le_max_left M_β0 1)
  have hf_ode_lip : ∀ s ∈ Icc (-R) t₀, ∀ y₁ y₂ : Vec3,
      ‖f_ode s y₁ - f_ode s y₂‖ ≤ (2 * K_lip) * ‖y₁ - y₂‖ := by
    intro s hs y₁ y₂
    have hr_pos : 0 < -s + ρ_c := by linarith [hs.2]
    have hcl1 := (clampVec3_props hr_pos).2.1 y₁
    have hcl2 := (clampVec3_props hr_pos).2.1 y₂
    have hlip_c := (clampVec3_props hr_pos).2.2 y₁ y₂
    calc ‖f_ode s y₁ - f_ode s y₂‖
        = ‖β_vec (s, clampVec3 (-s + ρ_c) y₁) - β_vec (s, clampVec3 (-s + ρ_c) y₂)‖ := by
          rw [hf_ode_apply, hf_ode_apply]
      _ ≤ K_lip * ‖clampVec3 (-s + ρ_c) y₁ - clampVec3 (-s + ρ_c) y₂‖ :=
          hβ_lip_ball s hs _ hcl1 _ hcl2
      _ ≤ K_lip * (2 * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left hlip_c hK_lip_pos.le
      _ = (2 * K_lip) * ‖y₁ - y₂‖ := by ring
  let r_nn : ℝ≥0 := ⟨R, hR.le⟩
  let L_nn : ℝ≥0 := ⟨L_val, hL_pos.le⟩
  let K_nn : ℝ≥0 := ⟨2 * K_lip, by positivity⟩
  let a_nn : ℝ≥0 := r_nn + L_nn * ⟨t₀ - (-R), by linarith [ht₀.1]⟩
  let t₀_sub : Icc (-R) t₀ := ⟨t₀, ⟨ht₀.1, le_rfl⟩⟩
  have hpic : IsPicardLindelof f_ode t₀_sub (0 : Vec3) a_nn r_nn L_nn K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      refine LipschitzWith.lipschitzOnWith ?_
      exact LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hf_ode_lip s hs y₁ y₂
    · intro y _
      exact hf_ode_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, trivial⟩)
    · intro s hs y _
      exact hf_ode_norm s hs y
    · change L_val * max (t₀ - t₀) (t₀ - (-R)) ≤ (a_nn : ℝ) - (r_nn : ℝ)
      rw [sub_self, max_eq_right (by linarith [ht₀.1])]
      have ha_sub : (a_nn : ℝ) - (r_nn : ℝ) = L_val * (t₀ - (-R)) := by
        change (R + L_val * (t₀ - (-R))) - R = L_val * (t₀ - (-R))
        ring
      rw [ha_sub]
  have hx₀_in_r : x₀ ∈ Metric.closedBall (0 : Vec3) (r_nn : ℝ) := by
    have hx₀_n : ‖x₀‖ ≤ -t₀ := by simpa [Metric.mem_closedBall] using hx₀
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x₀‖ ≤ R
    linarith [ht₀.1]
  obtain ⟨x, hxt₀, hx_deriv⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt hx₀_in_r
  have hx_cont : ContinuousOn x (Icc (-R) t₀) :=
    fun s hs => (hx_deriv s hs).continuousWithinAt
  -- Prove backward cone invariance `‖x s‖ ≤ -s` for all `s ∈ [-R, t₀]` using `W.lateral_outflow`.
  have hx_in_cone : ∀ s ∈ Icc (-R) t₀, x s ∈ Metric.closedBall (0 : Vec3) (-s) := by
    intro s₁ hs₁
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h_out
    have hgt_s₁ : -s₁ < ‖x s₁‖ := lt_of_not_ge h_out
    let φ : ℝ → ℝ := fun s => ‖x s‖ + s
    have hφ_cont : ContinuousOn φ (Icc s₁ t₀) :=
      (continuous_norm.comp_continuousOn (hx_cont.mono (fun s hs => ⟨le_trans hs₁.1 hs.1, hs.2⟩))).add
        continuousOn_id
    have hφ_s₁ : 0 < φ s₁ := by dsimp [φ]; linarith
    have hφ_t₀ : φ t₀ ≤ 0 := by
      dsimp [φ]; rw [hxt₀]
      have hx₀_n : ‖x₀‖ ≤ -t₀ := by simpa [Metric.mem_closedBall] using hx₀
      linarith
    let S_z : Set ℝ := {s ∈ Icc s₁ t₀ | φ s ≤ 0}
    have hSz_ne : S_z.Nonempty := ⟨t₀, ⟨hs₁.2, le_rfl⟩, hφ_t₀⟩
    have hSz_bdd : BddBelow S_z := ⟨s₁, fun s hs => hs.1.1⟩
    have hSz_closed : IsClosed S_z := by
      have hφ_ext_c : Continuous (fun s : ℝ => φ (max s₁ (min s t₀))) :=
        hφ_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          (fun s => ⟨le_max_left _ _, max_le hs₁.2 (min_le_right _ _)⟩)
      have hSz_eq : S_z = Icc s₁ t₀ ∩ {s : ℝ | φ (max s₁ (min s t₀)) ≤ 0} := by
        ext s
        simp only [S_z, mem_ofPred_eq, mem_inter_iff, and_congr_right_iff]
        intro hs
        rw [min_eq_left hs.2, max_eq_right hs.1]
      rw [hSz_eq]
      exact isClosed_Icc.inter (isClosed_le hφ_ext_c continuous_const)
    let s_star : ℝ := sInf S_z
    have hs_star_mem : s_star ∈ S_z := hSz_closed.csInf_mem hSz_ne hSz_bdd
    have hs₁_lt_star : s₁ < s_star :=
      lt_of_le_of_ne hs_star_mem.1.1 (fun heq => by rw [← heq] at hs_star_mem; linarith [hs_star_mem.2])
    -- Every `s ∈ [s₁, s_star)` has `φ s > 0`, and `φ s_star ≤ 0`.
    have hφ_pos_before : ∀ s ∈ Ico s₁ s_star, 0 < φ s := by
      intro s hs
      by_contra hle
      have hmem : s ∈ S_z := ⟨⟨hs.1, le_trans hs.2.le hs_star_mem.1.2⟩, not_lt.mp hle⟩
      exact not_le_of_gt hs.2 (csInf_le hSz_bdd hmem)
    -- By continuity of `φ` at `s_star`, choose `s₂ ∈ (s₁, s_star)` so `φ s < ρ_c` on `[s₂, s_star]`.
    have hφ_star_lt : φ s_star < ρ_c := by linarith [hs_star_mem.2, hρ_pos]
    have hc_star := hφ_cont s_star hs_star_mem.1
    rw [Metric.continuousWithinAt_iff] at hc_star
    obtain ⟨η_s, hη_s_pos, hη_s⟩ := hc_star (ρ_c - φ s_star) (by linarith)
    let s₂ : ℝ := max ((s₁ + s_star) / 2) (s_star - η_s / 2)
    have hs₂_gt_s₁ : s₁ < s₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs₂_lt_star : s₂ < s_star := max_lt (by linarith) (by linarith)
    have hφ_lt_ρ : ∀ s ∈ Icc s₂ s_star, φ s < ρ_c := by
      intro s hs
      have hsI : s ∈ Icc s₁ t₀ := ⟨le_trans hs₂_gt_s₁.le hs.1, le_trans hs.2 hs_star_mem.1.2⟩
      have hdist : dist s s_star < η_s := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
        have hge : s_star - η_s / 2 ≤ s := le_trans (le_max_right _ _) hs.1
        linarith
      have hclose := hη_s hsI hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).2]
    -- On `Ioo s₂ s_star`, `0 < φ s < ρ_c`, so `x'(s) = -β(s, x s)`, `x s ≠ 0`, and `φ'(s) ≥ -K_lip * φ(s)`.
    let Ψ : ℝ → ℝ := fun s => Real.exp (K_lip * s) * φ s
    have hΨ_cont : ContinuousOn Ψ (Icc s₂ s_star) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hφ_cont.mono (fun s hs => ⟨le_trans hs₂_gt_s₁.le hs.1, le_trans hs.2 hs_star_mem.1.2⟩))
    have hΨ_deriv : ∀ s ∈ Ioo s₂ s_star,
        ∃ dΨ : ℝ, HasDerivAt Ψ dΨ s ∧ 0 ≤ dΨ := by
      intro s hs
      have hs_pos_φ : 0 < φ s := hφ_pos_before s ⟨le_trans hs₂_gt_s₁.le hs.1.le, hs.2⟩
      have hs_lt_ρ : φ s < ρ_c := hφ_lt_ρ s ⟨hs.1.le, hs.2.le⟩
      have hs_full : s ∈ Ioo (-R) t₀ :=
        ⟨lt_of_le_of_lt hs₁.1 (lt_trans hs₂_gt_s₁ hs.1),
         lt_of_lt_of_le hs.2 hs_star_mem.1.2⟩
      have hs_cc_full : s ∈ Icc (-R) t₀ := ⟨hs_full.1.le, hs_full.2.le⟩
      have hx_deriv_at : HasDerivAt x (f_ode s (x s)) s :=
        (hx_deriv s hs_cc_full).hasDerivAt (Icc_mem_nhds hs_full.1 hs_full.2)
      have hxs_le_col : ‖x s‖ ≤ -s + ρ_c := by dsimp [φ] at hs_lt_ρ; linarith
      have hr_pos : 0 < -s + ρ_c := by linarith [hs_full.2]
      have hf_eq_β : f_ode s (x s) = β_vec (s, x s) := by
        rw [hf_ode_apply, (clampVec3_props hr_pos).1 (x s) hxs_le_col]
      rw [hf_eq_β] at hx_deriv_at
      have h_neg_s_pos : 0 < -s := by linarith [hs_full.2, ht₀.2]
      have hxs_pos : 0 < ‖x s‖ := by dsimp [φ] at hs_pos_φ; linarith
      have hxs_ne : x s ≠ 0 := norm_ne_zero_iff.mp hxs_pos.ne'
      have hd_norm := hasDerivAt_norm_vec3 hxs_ne hx_deriv_at
      have hd_φ : HasDerivAt φ
          ((∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, x s) i) + 1) s :=
        hd_norm.add (hasDerivAt_id s)
      have hd_exp : HasDerivAt (fun u => Real.exp (K_lip * u))
          (Real.exp (K_lip * s) * K_lip) s := by
        convert ((hasDerivAt_id s).const_mul K_lip).exp using 1 <;> simp
      refine ⟨(Real.exp (K_lip * s) * K_lip) * φ s +
        Real.exp (K_lip * s) * ((∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, x s) i) + 1),
        hd_exp.mul hd_φ, ?_⟩
      -- Compare `β_vec (s, x s)` with the boundary point `y_b = ((-s) / ‖x s‖) • x s` using `W.lateral_outflow`.
      let y_b : Vec3 := ((-s) / ‖x s‖) • x s
      have hyb_norm : ‖y_b‖ = -s := by
        dsimp [y_b]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg h_neg_s_pos.le hxs_pos.le),
            div_mul_cancel₀ _ hxs_pos.ne']
      let q_b : SpacetimePt4 := mkSpacetimePt4 s y_b
      have hqb_cone : q_b ∈ shrinkingCone4 R :=
        ⟨by simpa [q_b] using hs_cc_full.1,
         by simpa [q_b] using (lt_of_le_of_lt hs_cc_full.2 ht₀.2),
         by simpa [q_b, spatialPart4_mkSpacetimePt4] using hyb_norm.le⟩
      have hqb_adm : q_b ∈ windowAdmOpen4 W := hcone_sub hqb_cone
      have hqb_lat : ‖spatialPart4 q_b‖ = -q_b 0 := by
        simpa [q_b, spatialPart4_mkSpacetimePt4] using hyb_norm
      obtain ⟨hn_pos, hT_unit, _⟩ := hpt_adm q_b hqb_adm
      have hout := W.lateral_outflow q_b hqb_cone hqb_lat (admObserverVec4 g4 q_b)
        (by linarith [hT_unit]) (W.t_future_increasing q_b hqb_cone)
      -- Multiply `hout` by `admLapse4 g4 q_b > 0` and identify radial direction `y_b / ‖y_b‖ = x s / ‖x s‖`.
      have hdir_eq : ∀ i : Fin 3, (spatialPart4 q_b i) / ‖spatialPart4 q_b‖ = x s i / ‖x s‖ := by
        intro i
        rw [hqb_lat]
        dsimp only [q_b, y_b]
        rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, PiLp.smul_apply, smul_eq_mul]
        have hs0_ne : s ≠ 0 := by linarith [h_neg_s_pos]
        have hs_ne : -s ≠ 0 := h_neg_s_pos.ne'
        field_simp [hs0_ne, hs_ne, hxs_pos.ne']
      have hout_n := mul_le_mul_of_nonneg_left hout hn_pos.le
      rw [mul_zero] at hout_n
      have hout_simp : 1 + ∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, y_b) i ≥ 0 := by
        have hT0 : admLapse4 g4 q_b * admObserverVec4 g4 q_b 0 = 1 := by
          unfold admObserverVec4; exact mul_inv_cancel₀ hn_pos.ne'
        have hTi : ∀ i : Fin 3,
            admLapse4 g4 q_b * admObserverVec4 g4 q_b (spatialIdx4 i) = β_vec (s, y_b) i := by
          intro i
          have hβi : β_vec (s, y_b) i = - admShiftVec4 g4 q_b i := by
            rw [hβ_vec_eq (s, y_b)]; rfl
          rw [hβi]
          fin_cases i <;>
            (dsimp [admObserverVec4, spatialIdx4];
             rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn_pos.ne', neg_one_mul])
        have hexp_out : admLapse4 g4 q_b *
            (admObserverVec4 g4 q_b 0 +
              ∑ i : Fin 3, ((spatialPart4 q_b i) / ‖spatialPart4 q_b‖) *
                admObserverVec4 g4 q_b (spatialIdx4 i)) =
            1 + ∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, y_b) i := by
          rw [mul_add, hT0, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdir_eq i, ← mul_assoc, mul_comm (admLapse4 g4 q_b), mul_assoc, hTi i]
        linarith
      -- Bound the difference `|∑_i (x s i / ‖x s‖) (β_vec (s, x s) i - β_vec (s, y_b) i)| ≤ K_lip * φ s`.
      have hdiff_yb : ‖x s - y_b‖ = φ s := by
        have h1 : x s - y_b = (φ s / ‖x s‖) • x s := by
          dsimp [y_b, φ]
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hxs_pos.ne']; ring
        rw [h1, norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos_φ.le hxs_pos.le),
            div_mul_cancel₀ _ hxs_pos.ne']
      have hyb_in_col : y_b ∈ Metric.closedBall (0 : Vec3) (-s + ρ_c) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hxs_in_col : x s ∈ Metric.closedBall (0 : Vec3) (-s + ρ_c) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hxs_le_col
      have hlip_diff : ‖β_vec (s, x s) - β_vec (s, y_b)‖ ≤ K_lip * φ s := by
        rw [← hdiff_yb]
        exact hβ_lip_ball s hs_cc_full (x s) hxs_in_col y_b hyb_in_col
      have hcs_dot :
          |∑ i : Fin 3, (x s i / ‖x s‖) * (β_vec (s, x s) i - β_vec (s, y_b) i)| ≤
            ‖β_vec (s, x s) - β_vec (s, y_b)‖ := by
        let u_dir : Vec3 := (‖x s‖⁻¹) • x s
        have hu_norm : ‖u_dir‖ = 1 := by
          dsimp [u_dir]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxs_pos.le),
              inv_mul_cancel₀ hxs_pos.ne']
        have hinner_eq :
            (∑ i : Fin 3, (x s i / ‖x s‖) * (β_vec (s, x s) i - β_vec (s, y_b) i)) =
              @inner ℝ Vec3 _ u_dir (β_vec (s, x s) - β_vec (s, y_b)) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [u_dir]
          simp [div_eq_inv_mul, mul_comm]
        rw [hinner_eq]
        have hcs := abs_real_inner_le_norm u_dir (β_vec (s, x s) - β_vec (s, y_b))
        rwa [hu_norm, one_mul] at hcs
      have hsum_split :
          (∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, x s) i) =
            (∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, y_b) i) +
              ∑ i : Fin 3, (x s i / ‖x s‖) * (β_vec (s, x s) i - β_vec (s, y_b) i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hφ_deriv_ge : - (K_lip * φ s) ≤
          (∑ i : Fin 3, (x s i / ‖x s‖) * β_vec (s, x s) i) + 1 := by
        have habs_low := (abs_le.mp (le_trans hcs_dot hlip_diff)).1
        linarith [hout_simp, hsum_split, habs_low]
      have hexp_pos : 0 < Real.exp (K_lip * s) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_left hφ_deriv_ge hexp_pos.le
      linarith [hm,
        show (Real.exp (K_lip * s) * K_lip) * φ s + Real.exp (K_lip * s) * (-(K_lip * φ s)) = 0 by ring]
    choose dΨ_fn hdΨ_at hdΨ_nn using fun s : Ioo s₂ s_star => hΨ_deriv s.1 s.2
    let dΨ_ext : ℝ → ℝ := fun s => if hs : s ∈ Ioo s₂ s_star then dΨ_fn ⟨s, hs⟩ else 0
    have hΨ_mono : MonotoneOn Ψ (Icc s₂ s_star) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dΨ_ext)
        (convex_Icc s₂ s_star) hΨ_cont ?_ ?_
      · rw [interior_Icc]
        intro s hs
        dsimp [dΨ_ext]; split_ifs with h
        · exact (hdΨ_at ⟨s, hs⟩).hasDerivWithinAt
        · exact (h hs).elim
      · rw [interior_Icc]
        intro s hs
        dsimp [dΨ_ext]; split_ifs with h
        · exact hdΨ_nn ⟨s, hs⟩
        · exact (h hs).elim
    have hΨ_le := hΨ_mono ⟨le_rfl, hs₂_lt_star.le⟩ ⟨hs₂_lt_star.le, le_rfl⟩ hs₂_lt_star.le
    have hΨ_s₂_pos : 0 < Ψ s₂ :=
      mul_pos (Real.exp_pos _) (hφ_pos_before s₂ ⟨hs₂_gt_s₁.le, hs₂_lt_star⟩)
    have hΨ_star_np : Ψ s_star ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs_star_mem.2
    linarith
  -- Now `‖x s‖ ≤ -s < -s + ρ_c` on `[-R, t₀]`, so `f_ode s (x s) = - admShiftVec4 g4 (mkSpacetimePt4 s (x s))`.
  refine ⟨x, hxt₀, hx_cont, hx_in_cone, fun s hs => ?_⟩
  have hxs_le : ‖x s‖ ≤ -s := by simpa [Metric.mem_closedBall] using hx_in_cone s hs
  have hr_pos : 0 < -s + ρ_c := by linarith [hs.2]
  have hf_eq : f_ode s (x s) = - admShiftVec4 g4 (mkSpacetimePt4 s (x s)) := by
    rw [hf_ode_apply, (clampVec3_props hr_pos).1 (x s) (by linarith), hβ_vec_eq (s, x s)]
  rw [← hf_eq]
  exact hx_deriv s hs

/-- **Characteristic `T`-Curve Curvature Rank-Descent Inequality (`sliceCurvMax4_descent_le`)**:
For every rank `i : ℕ`, any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`), and
every `t ∈ [-R, 0)`,
`u_i(t) ≤ exp((2 i + 8) Λ ∫_{-R}^t H(s) ds) * (u_i(-R) + Λ * ∫_{-R}^t u_{i+1}(s) ds)`. -/
theorem sliceCurvMax4_descent_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    sliceCurvMax4 g4 i t ≤
      Real.exp (((2 * (i : ℝ) + 8) * Λ) * ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) *
        (sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s) := by
  intro g4
  by_cases hRt : t = -R
  · subst hRt
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul, add_zero, le_rfl]
  have ht_gt : -R < t := lt_of_le_of_ne ht.1 (Ne.symm hRt)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  have hτ_le_R : -t ≤ R := by linarith [ht.1]
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, _, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hSi_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W i).1
  obtain ⟨hH_c_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos hτ_le_R
  have hI_sub : Icc (-R) t ⊆ Icc (-R) (-(-t)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hH_c : ContinuousOn (windowDeformationMax4 dev Φ) (Icc (-R) t) := hH_c_full.mono hI_sub
  have hu1_c : ContinuousOn (sliceCurvMax4 g4 (i + 1)) (Icc (-R) t) :=
    (continuousOn_sliceCurvMax4 dev W (i + 1) hτ_pos hτ_le_R).mono hI_sub
  let K₁ : ℝ := (2 * (i : ℝ) + 8) * Λ
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  -- Show the bound for every `x₀ ∈ Metric.closedBall (0 : Vec3) (-t)` and take `csSup`.
  have hB_ne : (Metric.closedBall (0 : Vec3) (-t)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hτ_pos.le⟩
  unfold sliceCurvMax4
  refine csSup_le (hB_ne.image _) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  -- Restore `sliceCurvMax4 g4 i (-R)` on the RHS!
  change curvNorm4 g4 i (mkSpacetimePt4 t x₀) ≤
    Real.exp (K₁ * ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) *
      (sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s)
  obtain ⟨x, hxt, hx_cont, hx_ball, hx_deriv⟩ :=
    exists_backward_shift_curve_in_cone4 dev hR hΛ W ht hx₀
  let pt4 : ℝ → SpacetimePt4 := fun s => mkSpacetimePt4 s (x s)
  have hpt4_cone : ∀ s ∈ Icc (-R) t, pt4 s ∈ shrinkingCone4 R := fun s hs => by
    have hxs : ‖x s‖ ≤ -s := by simpa [Metric.mem_closedBall] using hx_ball s hs
    exact ⟨by simpa [pt4] using hs.1, by simpa [pt4] using (lt_of_le_of_lt hs.2 ht.2),
      by simpa [pt4, spatialPart4_mkSpacetimePt4] using hxs⟩
  have hpt4_adm : ∀ s ∈ Icc (-R) t, pt4 s ∈ windowAdmOpen4 W :=
    fun s hs => hcone_sub (hpt4_cone s hs)
  have hpt4_cont : ContinuousOn pt4 (Icc (-R) t) := by
    have hfn : pt4 = fun s : ℝ =>
        s • basisE4 0 + ∑ m : Fin 3, (x s m) • basisE4 (spatialIdx4 m) := by
      ext s μ
      rw [show pt4 s = mkSpacetimePt4 s (x s) from rfl, mkSpacetimePt4_eq_basis_sum]
    rw [hfn]
    refine (continuousOn_id.smul continuousOn_const).add (continuousOn_finsetSum _ fun m _ => ?_)
    exact (((EuclideanSpace.proj m : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont).smul
      continuousOn_const)
  -- Clamp `H` and `u_{i+1}` to `[-R, t]` for global `HasDerivAt` of integrals.
  let clampI : ℝ → ℝ := fun s => max (-R) (min s t)
  have hclamp_c : Continuous clampI := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_m : ∀ s : ℝ, clampI s ∈ Icc (-R) t := fun s =>
    ⟨le_max_left _ _, max_le ht.1 (min_le_right _ _)⟩
  have hclamp_id : ∀ s ∈ Icc (-R) t, clampI s = s := fun s hs => by
    dsimp [clampI]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let H_ext : ℝ → ℝ := fun s => windowDeformationMax4 dev Φ (clampI s)
  let U1_ext : ℝ → ℝ := fun s => sliceCurvMax4 g4 (i + 1) (clampI s)
  have hH_ext_c : Continuous H_ext := hH_c.comp_continuous hclamp_c hclamp_m
  have hU1_ext_c : Continuous U1_ext := hu1_c.comp_continuous hclamp_c hclamp_m
  -- Regularized Grönwall for `ψ_ε(s) = √(curvNormSq4 g4 i (pt4 s) + ε²)` (`ε > 0`), then `ε ↓ 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / (Real.exp (K₁ * ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let ψ : ℝ → ℝ := fun s => Real.sqrt (curvNormSq4 g4 i (pt4 s) + δ ^ 2)
  let I_H : ℝ → ℝ := fun s => ∫ u in (-R)..s, H_ext u
  let I_U1 : ℝ → ℝ := fun s => ∫ u in (-R)..s, U1_ext u
  let G_ant : ℝ → ℝ := fun s => Real.exp (- K₁ * I_H s) * ψ s - Λ * I_U1 s
  have hIH_d : ∀ s : ℝ, HasDerivAt I_H (H_ext s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hH_ext_c.intervalIntegrable (-R) s)
      (hH_ext_c.stronglyMeasurableAtFilter volume (nhds s)) hH_ext_c.continuousAt
  have hIU1_d : ∀ s : ℝ, HasDerivAt I_U1 (U1_ext s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hU1_ext_c.intervalIntegrable (-R) s)
      (hU1_ext_c.stronglyMeasurableAtFilter volume (nhds s)) hU1_ext_c.continuousAt
  have hG_cont : ContinuousOn G_ant (Icc (-R) t) := by
    have hψ_c : ContinuousOn ψ (Icc (-R) t) :=
      ((hSi_cd.continuousOn.comp hpt4_cont hpt4_adm).add continuousOn_const).sqrt
    have hexp_c : Continuous (fun s => Real.exp (- K₁ * I_H s)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun s => (hIH_d s).continuousAt))
    have hIU_c : Continuous (fun s => Λ * I_U1 s) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun s => (hIU1_d s).continuousAt)
    exact (hexp_c.continuousOn.mul hψ_c).sub hIU_c.continuousOn
  have hG_deriv_np : ∀ s ∈ Ioo (-R) t,
      ∃ dG : ℝ, HasDerivAt G_ant dG s ∧ dG ≤ 0 := by
    intro s hs
    have hcc : s ∈ Icc (-R) t := ⟨hs.1.le, hs.2.le⟩
    have hp_cone := hpt4_cone s hcc
    have hp_adm := hpt4_adm s hcc
    have hx_d_at : HasDerivAt x (- admShiftVec4 g4 (pt4 s)) s :=
      (hx_deriv s hcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hpt4_d : HasDerivAt pt4
        (basisE4 0 + ∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) • basisE4 (spatialIdx4 m)) s := by
      have hfn : pt4 = fun u : ℝ =>
          u • basisE4 0 + ∑ m : Fin 3, (x u m) • basisE4 (spatialIdx4 m) := by
        ext u μ
        rw [show pt4 u = mkSpacetimePt4 u (x u) from rfl, mkSpacetimePt4_eq_basis_sum]
      have hd0 : HasDerivAt (fun u : ℝ => u • basisE4 0) (basisE4 0) s := by
        simpa using (hasDerivAt_id s).smul_const (basisE4 0)
      have hdm : HasDerivAt (fun u : ℝ => ∑ m : Fin 3, (x u m) • basisE4 (spatialIdx4 m))
          (∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) • basisE4 (spatialIdx4 m)) s := by
        refine HasDerivAt.fun_sum fun m _ => ?_
        have hpm : HasDerivAt (fun u : ℝ => x u m) (- admShiftVec4 g4 (pt4 s) m) s :=
          (EuclideanSpace.proj m : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hx_d_at
        exact hpm.smul_const (basisE4 (spatialIdx4 m))
      have hsum_d : HasDerivAt
          (fun u : ℝ => u • basisE4 0 + ∑ m : Fin 3, (x u m) • basisE4 (spatialIdx4 m))
          (basisE4 0 + ∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) • basisE4 (spatialIdx4 m)) s :=
        hd0.add hdm
      rwa [← hfn] at hsum_d
    have hSi_diff : DifferentiableAt ℝ (curvNormSq4 g4 i) (pt4 s) :=
      ((hSi_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
    have hS_comp : HasDerivAt (fun u => curvNormSq4 g4 i (pt4 u))
        (fderiv ℝ (curvNormSq4 g4 i) (pt4 s)
          (basisE4 0 + ∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) • basisE4 (spatialIdx4 m))) s :=
      hSi_diff.hasFDerivAt.comp_hasDerivAt s hpt4_d
    -- Identify the tangent vector with `v_T = admLapse4 g4 (pt4 s) • admObserverVec4 g4 (pt4 s)`.
    obtain ⟨hn_pos, hunit, _⟩ := hpt_adm (pt4 s) hp_adm
    let v_T : Fin 4 → ℝ := fun μ => admLapse4 g4 (pt4 s) * admObserverVec4 g4 (pt4 s) μ
    have hv_T_0 : v_T 0 = 1 := by
      dsimp [v_T]; unfold admObserverVec4; exact mul_inv_cancel₀ hn_pos.ne'
    have hv_T_sp : ∀ m : Fin 3, v_T (spatialIdx4 m) = - admShiftVec4 g4 (pt4 s) m := by
      intro m
      fin_cases m <;>
        (dsimp [v_T, admObserverVec4, spatialIdx4];
         rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn_pos.ne', neg_one_mul])
    have hfderiv_eq :
        fderiv ℝ (curvNormSq4 g4 i) (pt4 s)
          (basisE4 0 + ∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) • basisE4 (spatialIdx4 m)) =
        ∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s) := by
      rw [map_add, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      change pderivE4 0 (curvNormSq4 g4 i) (pt4 s) +
        ∑ m : Fin 3, (- admShiftVec4 g4 (pt4 s) m) *
          pderivE4 (spatialIdx4 m) (curvNormSq4 g4 i) (pt4 s) = _
      rw [Fin.sum_univ_four, Fin.sum_univ_three, hv_T_0,
          ← hv_T_sp 0, ← hv_T_sp 1, ← hv_T_sp 2]
      dsimp [spatialIdx4]; ring
    rw [hfderiv_eq] at hS_comp
    -- Bound `|∑_λ v_T^λ ∂_λ S|` via `directional_pderiv_genObserverNormSq4_le`.
    have hv_T_norm :
        Real.sqrt (dotProduct v_T
          ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) ≤ Λ := by
      have hquad : dotProduct v_T
          ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T) =
          (admLapse4 g4 (pt4 s)) ^ 2 *
            dotProduct (admObserverVec4 g4 (pt4 s))
              ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec
                (admObserverVec4 g4 (pt4 s))) := by
        dsimp [v_T]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [hquad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
          (adm_unitObserverMetric4_coord_bounds dev hΛ W hp_cone).2.2.2, mul_one]
      exact (W.lapse_bounds (pt4 s) hp_cone).2.2
    have hT_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => admObserverVec4 g4 q μ) (pt4 s) :=
      fun μ => (((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
    have hFi_cd : ∀ I : Fin (i + 4) → Fin 4,
        ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 i q I) (windowAdmOpen4 W) :=
      contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian i 1
        (fun a b => (hg4_cd a b).of_le (by simp))
    have hFi_diff : ∀ I : Fin (i + 4) → Fin 4,
        DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 i q I) (pt4 s) :=
      fun I => ((hFi_cd I).contDiffAt (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
    have hdir := directional_pderiv_genObserverNormSq4_le hU_adm
      (fun a b => (hg4_cd a b).of_le (WithTop.coe_le_coe.mpr le_top))
      hvac.lorentzian hp_adm hT_diff hunit hFi_diff v_T
    rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hdir
    change |∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)| ≤ _ at hdir
    have hd' :
        |∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)| ≤
          2 * Real.sqrt (dotProduct v_T
              ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
            curvNorm4 g4 (i + 1) (pt4 s) * curvNorm4 g4 i (pt4 s) +
          (4 * ((i + 4 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_T
              ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
            observerDeformationNorm4 g4 (pt4 s) * (curvNorm4 g4 i (pt4 s)) ^ 2 := by
      simpa [curvNorm4, iteratedCovRiemannGen4_succ] using hdir
    have hs_ico : s ∈ Ico (-R) (0 : ℝ) := ⟨hs.1.le, lt_trans hs.2 ht.2⟩
    have hH_bdd : BddAbove
        ((fun y : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 s y)) ''
          Metric.closedBall 0 (-s)) := by
      have hadm_cont := (contDiffOn_adm_fields4 W.chart.open_target
        (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
          W.chart.open_target Subset.rfl W.eq_symm_on_target)
        (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
          W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
      have hslice_det : ∀ y ∈ Metric.closedBall (0 : Vec3) (-s),
          mkSpacetimePt4 s y ∈ W.chart.target ∩ {x0 | 0 < (admSpatialBlock4 g4 x0).det} := by
        intro y hy
        have hy_le : ‖y‖ ≤ -s := by simpa [Metric.mem_closedBall] using hy
        have hcy : mkSpacetimePt4 s y ∈ shrinkingCone4 R :=
          ⟨by simpa using hs_ico.1, by simpa using hs_ico.2,
           by simpa [spatialPart4_mkSpacetimePt4] using hy_le⟩
        have hay := hcone_sub hcy
        exact ⟨hay.1, hay.2.det_pos⟩
      exact ((isCompact_closedBall (0 : Vec3) (-s)).image_of_continuousOn
        (hadm_cont.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_det)).bddAbove
    have hdef_le : observerDeformationNorm4 g4 (pt4 s) ≤ windowDeformationMax4 dev Φ s :=
      le_csSup hH_bdd ⟨x s, hx_ball s hcc, rfl⟩
    have hu1_le : curvNorm4 g4 (i + 1) (pt4 s) ≤ sliceCurvMax4 g4 (i + 1) s :=
      curvNorm4_le_sliceCurvMax4 dev W (i + 1) hs_ico (hx_ball s hcc)
    have hS_nn := genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit
      (iteratedCovRiemannGen4 g4 i (pt4 s))
    have hψ_pos : 0 < ψ s := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hS_nn (sq_pos_of_pos hδ_pos))
    have hFi_nn : 0 ≤ curvNorm4 g4 i (pt4 s) := by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
    have hFi_le_ψ : curvNorm4 g4 i (pt4 s) ≤ ψ s := by
      rw [curvNorm4_eq_sqrt]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hFi_sq_le_ψ : (curvNorm4 g4 i (pt4 s)) ^ 2 ≤ (ψ s) ^ 2 :=
      pow_le_pow_left₀ hFi_nn hFi_le_ψ 2
    have hd_ψ : HasDerivAt ψ
        ((∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s)) s :=
      (hS_comp.add_const (δ ^ 2)).sqrt (ne_of_gt (add_pos_of_nonneg_of_pos hS_nn (sq_pos_of_pos hδ_pos)))
    have hd_exp : HasDerivAt (fun u => Real.exp (- K₁ * I_H u))
        (Real.exp (- K₁ * I_H s) * (- K₁ * H_ext s)) s :=
      ((hIH_d s).const_mul (- K₁)).exp
    have hd_G := (hd_exp.mul hd_ψ).sub ((hIU1_d s).const_mul Λ)
    refine ⟨_, hd_G, ?_⟩
    have hH_eq_s : H_ext s = windowDeformationMax4 dev Φ s := by dsimp [H_ext]; rw [hclamp_id s hcc]
    have hU1_eq_s : U1_ext s = sliceCurvMax4 g4 (i + 1) s := by dsimp [U1_ext]; rw [hclamp_id s hcc]
    rw [hH_eq_s, hU1_eq_s]
    have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hcc)
    have hu1_s_nn : 0 ≤ sliceCurvMax4 g4 (i + 1) s := sliceCurvMax4_nonneg dev W (i + 1) hs_ico
    -- Bound numerator `∑_λ v_T^λ ∂_λ S ≤ 2 Λ u_{i+1}(s) ψ(s) + 2 K₁ H(s) ψ(s)²`.
    have ht1 : 2 * Real.sqrt (dotProduct v_T
          ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
        curvNorm4 g4 (i + 1) (pt4 s) * curvNorm4 g4 i (pt4 s) ≤
        2 * Λ * sliceCurvMax4 g4 (i + 1) s * ψ s := by
      have hp1 : Real.sqrt (dotProduct v_T
            ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
          curvNorm4 g4 (i + 1) (pt4 s) ≤ Λ * sliceCurvMax4 g4 (i + 1) s :=
        mul_le_mul hv_T_norm hu1_le
          (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _) hΛ_pos.le
      have hp2 := mul_le_mul hp1 hFi_le_ψ hFi_nn (mul_nonneg hΛ_pos.le hu1_s_nn)
      have hm := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have ht2 : (4 * ((i + 4 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_T
          ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
        observerDeformationNorm4 g4 (pt4 s) * (curvNorm4 g4 i (pt4 s)) ^ 2 ≤
        2 * K₁ * windowDeformationMax4 dev Φ s * (ψ s) ^ 2 := by
      have hp1 : Real.sqrt (dotProduct v_T
            ((unitObserverMetric4 g4 (pt4 s) (admObserverVec4 g4 (pt4 s))).mulVec v_T)) *
          observerDeformationNorm4 g4 (pt4 s) ≤ Λ * windowDeformationMax4 dev Φ s :=
        mul_le_mul hv_T_norm hdef_le (Real.sqrt_nonneg _) hΛ_pos.le
      have hp2 := mul_le_mul hp1 hFi_sq_le_ψ (sq_nonneg _) (mul_nonneg hΛ_pos.le hH_s_nn)
      have hm := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ 4 * ((i : ℝ) + 4))
      push_cast at hd' ⊢
      have hrw : (4 * ((i : ℝ) + 4)) * ((Λ * windowDeformationMax4 dev Φ s) * (ψ s) ^ 2) =
          2 * K₁ * windowDeformationMax4 dev Φ s * (ψ s) ^ 2 := by dsimp [K₁]; ring
      linarith
    have hnum_le : ∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s) ≤
        2 * ψ s * (Λ * sliceCurvMax4 g4 (i + 1) s + K₁ * windowDeformationMax4 dev Φ s * ψ s) := by
      have habs := (abs_le.mp hd').2
      push_cast at habs ht2
      linarith [habs, ht1, ht2,
        show 2 * Λ * sliceCurvMax4 g4 (i + 1) s * ψ s +
            2 * K₁ * windowDeformationMax4 dev Φ s * (ψ s) ^ 2 =
          2 * ψ s * (Λ * sliceCurvMax4 g4 (i + 1) s +
            K₁ * windowDeformationMax4 dev Φ s * ψ s) by ring]
    have hdiv_le :
        (∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s) -
          K₁ * windowDeformationMax4 dev Φ s * ψ s ≤ Λ * sliceCurvMax4 g4 (i + 1) s := by
      have h1 : (∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s) ≤
          Λ * sliceCurvMax4 g4 (i + 1) s + K₁ * windowDeformationMax4 dev Φ s * ψ s := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * ψ s)]
        linarith
      linarith
    have hIH_nn : 0 ≤ I_H s :=
      intervalIntegral.integral_nonneg hcc.1 fun u _ =>
        hH_nn_full (clampI u) (hI_sub (hclamp_m u))
    have hexp_le1 : Real.exp (- K₁ * I_H s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hIH_nn)
    have hprod_le :
        (Real.exp (- K₁ * I_H s) * (- K₁ * windowDeformationMax4 dev Φ s)) * ψ s +
          Real.exp (- K₁ * I_H s) *
            ((∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s)) ≤
        Λ * sliceCurvMax4 g4 (i + 1) s := by
      calc (Real.exp (- K₁ * I_H s) * (- K₁ * windowDeformationMax4 dev Φ s)) * ψ s +
            Real.exp (- K₁ * I_H s) *
              ((∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s))
          = Real.exp (- K₁ * I_H s) *
              ((∑ lam : Fin 4, v_T lam * pderivE4 lam (curvNormSq4 g4 i) (pt4 s)) / (2 * ψ s) -
                K₁ * windowDeformationMax4 dev Φ s * ψ s) := by ring
        _ ≤ Real.exp (- K₁ * I_H s) * (Λ * sliceCurvMax4 g4 (i + 1) s) :=
            mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
        _ ≤ 1 * (Λ * sliceCurvMax4 g4 (i + 1) s) :=
            mul_le_mul_of_nonneg_right hexp_le1 (mul_nonneg hΛ_pos.le hu1_s_nn)
        _ = Λ * sliceCurvMax4 g4 (i + 1) s := one_mul _
    linarith
  choose dG_fn hdG_at hdG_np using fun s : Ioo (-R) t => hG_deriv_np s.1 s.2
  let dG_ext : ℝ → ℝ := fun s => if hs : s ∈ Ioo (-R) t then dG_fn ⟨s, hs⟩ else 0
  have hG_anti : AntitoneOn G_ant (Icc (-R) t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := dG_ext)
      (convex_Icc (-R) t) hG_cont ?_ ?_
    · rw [interior_Icc]; intro s hs; dsimp [dG_ext]; split_ifs with h
      · exact (hdG_at ⟨s, hs⟩).hasDerivWithinAt
      · exact (h hs).elim
    · rw [interior_Icc]; intro s hs; dsimp [dG_ext]; split_ifs with h
      · exact hdG_np ⟨s, hs⟩
      · exact (h hs).elim
  have hG_le := hG_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp [G_ant, I_H, I_U1] at hG_le
  rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
      mul_zero, mul_zero, Real.exp_zero, one_mul, sub_zero] at hG_le
  have hint_H_eq : (∫ u in (-R)..t, H_ext u) = ∫ u in (-R)..t, windowDeformationMax4 dev Φ u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.1] at hu; dsimp [H_ext]; rw [hclamp_id u hu]
  have hint_U1_eq : (∫ u in (-R)..t, U1_ext u) = ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.1] at hu; dsimp [U1_ext]; rw [hclamp_id u hu]
  rw [hint_H_eq, hint_U1_eq] at hG_le
  let E_fac := Real.exp (K₁ * ∫ u in (-R)..t, windowDeformationMax4 dev Φ u)
  have hE_pos : 0 < E_fac := Real.exp_pos _
  have hE_ge1 : 1 ≤ E_fac := by
    dsimp [E_fac]
    exact Real.one_le_exp (mul_nonneg hK₁_nn
      (intervalIntegral.integral_nonneg ht.1 fun u hu => hH_nn_full u (hI_sub hu)))
  have hm := mul_le_mul_of_nonneg_left hG_le hE_pos.le
  have hcancel : E_fac * Real.exp (- K₁ * ∫ u in (-R)..t, windowDeformationMax4 dev Φ u) = 1 := by
    dsimp [E_fac]; rw [← Real.exp_add]; simp
  have hψ_t_le : ψ t ≤ E_fac * (ψ (-R) + Λ * ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u) := by
    have hrew : E_fac * (Real.exp (- K₁ * ∫ u in (-R)..t, windowDeformationMax4 dev Φ u) * ψ t -
        Λ * ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u) =
        ψ t - E_fac * (Λ * ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u) := by
      calc _ = (E_fac * Real.exp (- K₁ * ∫ u in (-R)..t, windowDeformationMax4 dev Φ u)) * ψ t -
               E_fac * (Λ * ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hrew] at hm
    linarith
  have hlhs_le_ψ : curvNorm4 g4 i (mkSpacetimePt4 t x₀) ≤ ψ t := by
    dsimp [ψ, pt4]; rw [hxt, curvNorm4_eq_sqrt]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hψ_R_le : ψ (-R) ≤ sliceCurvMax4 g4 i (-R) + δ := by
    have hpR_adm := hpt4_adm (-R) ⟨le_rfl, ht.1⟩
    have hSR_nn := genObserverNormSq4_nonneg hvac.lorentzian hpR_adm (hpt_adm _ hpR_adm).2.1
      (iteratedCovRiemannGen4 g4 i (pt4 (-R)))
    have hFR_nn : 0 ≤ curvNorm4 g4 i (pt4 (-R)) := by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _
    have h1 : ψ (-R) ≤ curvNorm4 g4 i (pt4 (-R)) + δ := by
      dsimp [ψ]
      rw [← Real.sqrt_sq (add_nonneg hFR_nn hδ_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, curvNorm4_sq g4 i _ hSR_nn]
      linarith [mul_nonneg hFR_nn hδ_pos.le]
    have h2 : curvNorm4 g4 i (pt4 (-R)) ≤ sliceCurvMax4 g4 i (-R) :=
      curvNorm4_le_sliceCurvMax4 dev W i ⟨le_rfl, neg_lt_zero.mpr hR⟩ (hx_ball (-R) ⟨le_rfl, ht.1⟩)
    linarith
  have hEδ_le : E_fac * δ ≤ ε := by
    dsimp [δ]
    calc E_fac * (ε / (E_fac + 1)) = ε * (E_fac / (E_fac + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  have hm_R := mul_le_mul_of_nonneg_left
    (add_le_add_right hψ_R_le (Λ * ∫ u in (-R)..t, sliceCurvMax4 g4 (i + 1) u)) hE_pos.le
  dsimp [E_fac] at hψ_t_le hm_R hEδ_le
  linarith

/-! ### 5. Rank-6 Scaled Energy Induction and 3-Pass Pointwise Curvature Bootstrap (Eq. 6) -/

/-- Monotonicity of negative-time power bounds on `(0, R]`: if `0 < τ ≤ R` and `β ≤ α`, then
`τ ^ α ≤ R ^ (α - β) * τ ^ β`. -/
lemma rpow_le_rpow_of_le_radius {τ R α β : ℝ} (hτ : 0 < τ) (hτR : τ ≤ R) (hβα : β ≤ α) :
    τ ^ α ≤ R ^ (α - β) * τ ^ β := by
  have hsub : 0 ≤ α - β := sub_nonneg.mpr hβα
  have h1 : τ ^ (α - β) ≤ R ^ (α - β) := Real.rpow_le_rpow hτ.le hτR hsub
  have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hτ.le β)
  have hadd : τ ^ (α - β) * τ ^ β = τ ^ α := by
    rw [← Real.rpow_add hτ, sub_add_cancel]
  rwa [hadd] at hm

/-- Symmetric `L^∞`–`L^2` factorization of `sliceQuadCurvL24`:
`sliceQuadCurvL24 g4 i m s ≤ sliceCurvMax4 g4 (min i m) s * sliceCurvEnergy4 g4 (max i m) s`. -/
lemma sliceQuadCurvL24_le_min_max {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (i m : ℕ)
    {s : ℝ} (hs : s ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    sliceQuadCurvL24 g4 i m s ≤
      sliceCurvMax4 g4 (min i m) s * sliceCurvEnergy4 g4 (max i m) s := by
  intro g4
  rcases le_total i m with him | hmi
  · rw [min_eq_left him, max_eq_right him]
    exact sliceQuadCurvL24_le_sliceCurvMax4_mul_energy dev W i m hs
  · rw [min_eq_right hmi, max_eq_left hmi, sliceQuadCurvL24_symm]
    exact sliceQuadCurvL24_le_sliceCurvMax4_mul_energy dev W m i hs

/-- Monotonicity of `sobolevCurvConst4 Λ k` in the rank `k : ℕ` (`Λ ≥ 2`). -/
lemma sobolevCurvConst4_mono {Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {k j : ℕ} (hkj : k ≤ j) :
    sobolevCurvConst4 Λ k ≤ sobolevCurvConst4 Λ j := by
  unfold sobolevCurvConst4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hV_pos : 0 < Real.sqrt unitClosedBallVol3 := Real.sqrt_pos.mpr unitClosedBallVol3_pos
  have hkj_r : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
  have hsq : (2 * (k : ℝ) + 10) ^ 2 ≤ (2 * (j : ℝ) + 10) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Pointwise Sobolev bound from three consecutive scaled energy bounds with common offset `θ`:
if `w_{k + r}(s) ≤ M * (-s) ^ (-(k + r) - θ)` for `r = 0, 1, 2` (`0 ≤ M`), then
`u_k(s) ≤ 12 * sobolevCurvConst4 Λ k * M * (1 + (-s)² H(s)²) * (-s) ^ (-k - 3/2 - θ)`. -/
lemma sobolev_curvMax_from_scaled_energies {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {k : ℕ} {θ M_e s : ℝ} (_hM : 0 ≤ M_e) (hs : s ∈ Ico (-R) (0 : ℝ))
    (hw0 : sliceCurvEnergy4 (dev.pullbackMetric Φ) k s ≤ M_e * (-s) ^ (- (k : ℝ) - θ))
    (hw1 : sliceCurvEnergy4 (dev.pullbackMetric Φ) (k + 1) s ≤
      M_e * (-s) ^ (- ((k + 1 : ℕ) : ℝ) - θ))
    (hw2 : sliceCurvEnergy4 (dev.pullbackMetric Φ) (k + 2) s ≤
      M_e * (-s) ^ (- ((k + 2 : ℕ) : ℝ) - θ)) :
    sliceCurvMax4 (dev.pullbackMetric Φ) k s ≤
      (12 * sobolevCurvConst4 Λ k * M_e) *
        (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
        (-s) ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
  let g4 := dev.pullbackMetric Φ
  let τ : ℝ := -s
  have hτ_pos : 0 < τ := neg_pos.mpr hs.2
  let H : ℝ := windowDeformationMax4 dev Φ s
  have hH_nn : 0 ≤ H := by
    obtain ⟨_, hnn, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos (by dsimp [τ]; linarith [hs.1])
    exact hnn s ⟨hs.1, by dsimp [τ]; linarith⟩
  let D_s : ℝ := τ⁻¹ + H
  have hD_pos : 0 < D_s := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ_pos) hH_nn
  obtain ⟨hD32, hD12, _, hDm12⟩ := sobolev_scale_terms_le hτ_pos hH_nn
  have hsob := sliceCurvMax4_le_sobolev4 dev hΛ W k hs
  let W_H : ℝ := 4 * (1 + τ ^ 2 * H ^ 2)
  have hWH_nn : 0 ≤ W_H := by dsimp [W_H]; positivity
  have ht0 : (D_s * Real.sqrt D_s) * sliceCurvEnergy4 g4 k s ≤
      W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    have hm := mul_le_mul hD32 hw0 (Real.sqrt_nonneg _)
      (mul_nonneg hWH_nn (Real.rpow_nonneg hτ_pos.le _))
    have hrw : (W_H * τ ^ (-(3 : ℝ) / 2)) * (M_e * τ ^ (- (k : ℝ) - θ)) =
        W_H * M_e * (τ ^ (-(3 : ℝ) / 2) * τ ^ (- (k : ℝ) - θ)) := by ring
    rw [hrw, ← Real.rpow_add hτ_pos] at hm
    have he : -(3 : ℝ) / 2 + (- (k : ℝ) - θ) = - (k : ℝ) - (3 : ℝ) / 2 - θ := by ring
    rwa [he] at hm
  have ht1 : Real.sqrt D_s * sliceCurvEnergy4 g4 (k + 1) s ≤
      W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    have hm := mul_le_mul hD12 hw1 (Real.sqrt_nonneg _)
      (mul_nonneg hWH_nn (Real.rpow_nonneg hτ_pos.le _))
    have hrw : (W_H * τ ^ (-(1 : ℝ) / 2)) * (M_e * τ ^ (- ((k + 1 : ℕ) : ℝ) - θ)) =
        W_H * M_e * (τ ^ (-(1 : ℝ) / 2) * τ ^ (- ((k + 1 : ℕ) : ℝ) - θ)) := by ring
    rw [hrw, ← Real.rpow_add hτ_pos] at hm
    have he : -(1 : ℝ) / 2 + (- ((k + 1 : ℕ) : ℝ) - θ) = - (k : ℝ) - (3 : ℝ) / 2 - θ := by
      push_cast; ring
    rwa [he] at hm
  have ht2 : (Real.sqrt D_s)⁻¹ * sliceCurvEnergy4 g4 (k + 2) s ≤
      W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    have hm := mul_le_mul hDm12 hw2 (Real.sqrt_nonneg _)
      (mul_nonneg hWH_nn (Real.rpow_nonneg hτ_pos.le _))
    have hrw : (W_H * τ ^ ((1 : ℝ) / 2)) * (M_e * τ ^ (- ((k + 2 : ℕ) : ℝ) - θ)) =
        W_H * M_e * (τ ^ ((1 : ℝ) / 2) * τ ^ (- ((k + 2 : ℕ) : ℝ) - θ)) := by ring
    rw [hrw, ← Real.rpow_add hτ_pos] at hm
    have he : (1 : ℝ) / 2 + (- ((k + 2 : ℕ) : ℝ) - θ) = - (k : ℝ) - (3 : ℝ) / 2 - θ := by
      push_cast; ring
    rwa [he] at hm
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht0 ht1) ht2)
    (sobolevCurvConst4_pos hΛ k).le
  have hrhs : sobolevCurvConst4 Λ k *
        (W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
          W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
          W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ)) =
      (12 * sobolevCurvConst4 Λ k * M_e) * (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
        (-s) ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    dsimp [W_H, τ, H]; ring
  rw [hrhs] at hsum
  exact le_trans hsob hsum

/-- Pointwise Sobolev bound keeping the top energy `w_{k+2}(s)` linear with `H`-free weight
`(-s) ^ (1 / 2)` (used for the critical ranks `j = 2, 3` where `k + 2 = j`). -/
lemma sobolev_curvMax_split_top_energy {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {k : ℕ} {θ M_e s : ℝ} (_hM : 0 ≤ M_e) (hs : s ∈ Ico (-R) (0 : ℝ))
    (hw0 : sliceCurvEnergy4 (dev.pullbackMetric Φ) k s ≤ M_e * (-s) ^ (- (k : ℝ) - θ))
    (hw1 : sliceCurvEnergy4 (dev.pullbackMetric Φ) (k + 1) s ≤
      M_e * (-s) ^ (- ((k + 1 : ℕ) : ℝ) - θ)) :
    sliceCurvMax4 (dev.pullbackMetric Φ) k s ≤
      (8 * sobolevCurvConst4 Λ k * M_e) *
        (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
        (-s) ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
      sobolevCurvConst4 Λ k * (-s) ^ ((1 : ℝ) / 2) *
        sliceCurvEnergy4 (dev.pullbackMetric Φ) (k + 2) s := by
  let g4 := dev.pullbackMetric Φ
  let τ : ℝ := -s
  have hτ_pos : 0 < τ := neg_pos.mpr hs.2
  let H : ℝ := windowDeformationMax4 dev Φ s
  have hH_nn : 0 ≤ H := by
    obtain ⟨_, hnn, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos (by dsimp [τ]; linarith [hs.1])
    exact hnn s ⟨hs.1, by dsimp [τ]; linarith⟩
  let D_s : ℝ := τ⁻¹ + H
  obtain ⟨hD32, hD12, hDm12_free, _⟩ := sobolev_scale_terms_le hτ_pos hH_nn
  have hsob := sliceCurvMax4_le_sobolev4 dev hΛ W k hs
  let W_H : ℝ := 4 * (1 + τ ^ 2 * H ^ 2)
  have hWH_nn : 0 ≤ W_H := by dsimp [W_H]; positivity
  have ht0 : (D_s * Real.sqrt D_s) * sliceCurvEnergy4 g4 k s ≤
      W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    have hm := mul_le_mul hD32 hw0 (Real.sqrt_nonneg _)
      (mul_nonneg hWH_nn (Real.rpow_nonneg hτ_pos.le _))
    have hrw : (W_H * τ ^ (-(3 : ℝ) / 2)) * (M_e * τ ^ (- (k : ℝ) - θ)) =
        W_H * M_e * (τ ^ (-(3 : ℝ) / 2) * τ ^ (- (k : ℝ) - θ)) := by ring
    rw [hrw, ← Real.rpow_add hτ_pos] at hm
    have he : -(3 : ℝ) / 2 + (- (k : ℝ) - θ) = - (k : ℝ) - (3 : ℝ) / 2 - θ := by ring
    rwa [he] at hm
  have ht1 : Real.sqrt D_s * sliceCurvEnergy4 g4 (k + 1) s ≤
      W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) := by
    have hm := mul_le_mul hD12 hw1 (Real.sqrt_nonneg _)
      (mul_nonneg hWH_nn (Real.rpow_nonneg hτ_pos.le _))
    have hrw : (W_H * τ ^ (-(1 : ℝ) / 2)) * (M_e * τ ^ (- ((k + 1 : ℕ) : ℝ) - θ)) =
        W_H * M_e * (τ ^ (-(1 : ℝ) / 2) * τ ^ (- ((k + 1 : ℕ) : ℝ) - θ)) := by ring
    rw [hrw, ← Real.rpow_add hτ_pos] at hm
    have he : -(1 : ℝ) / 2 + (- ((k + 1 : ℕ) : ℝ) - θ) = - (k : ℝ) - (3 : ℝ) / 2 - θ := by
      push_cast; ring
    rwa [he] at hm
  have ht2 : (Real.sqrt D_s)⁻¹ * sliceCurvEnergy4 g4 (k + 2) s ≤
      τ ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 (k + 2) s :=
    mul_le_mul_of_nonneg_right hDm12_free (Real.sqrt_nonneg _)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht0 ht1) ht2)
    (sobolevCurvConst4_pos hΛ k).le
  have hrhs : sobolevCurvConst4 Λ k *
        (W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
          W_H * M_e * τ ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
          τ ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 (k + 2) s) =
      (8 * sobolevCurvConst4 Λ k * M_e) * (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
        (-s) ^ (- (k : ℝ) - (3 : ℝ) / 2 - θ) +
      sobolevCurvConst4 Λ k * (-s) ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 (k + 2) s := by
    dsimp [W_H, τ, H]; ring
  rw [hrhs] at hsum
  exact le_trans hsob hsum

/-- Subcritical rank-`j` commuted energy step (`1 ≤ j ≤ 6`): when `w_r(s) ≤ M_e * (-s) ^ (-r - θ)`
already holds for all `r ≤ N` covering `min i (j - 1 - i) + 2 ≤ N` and `max i (j - 1 - i) ≤ N`
for every `i < j`, and `|(1 / 2 - j - 2 * θ)| ≥ 1 / 100`, `w_j(t)` satisfies
`w_j(t) ≤ M_new * (-t) ^ (min 0 (1 / 2 - j - 2 * θ) - 2 * δ)` on `[-R, 0)`. -/
lemma rank_energy_step_subcritical {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ δ ε_low K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ δ)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ δ)
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    {N j : ℕ} (hj_le6 : j ≤ 6)
    (hcov : ∀ i < j, min i (j - 1 - i) + 2 ≤ N ∧ max i (j - 1 - i) ≤ N)
    {θ M_e : ℝ} (hM_e : 1 ≤ M_e)
    (hβ_gap : (1 : ℝ) / 100 ≤ |(1 : ℝ) / 2 - (j : ℝ) - 2 * θ|)
    (hw_prev : ∀ r ≤ N, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) r s ≤ M_e * (-s) ^ (- (r : ℝ) - θ)) :
    ∃ M_j : ℝ, 1 ≤ M_j ∧
      ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvEnergy4 (dev.pullbackMetric Φ) j t ≤
          M_j * (-t) ^ (min 0 ((1 : ℝ) / 2 - (j : ℝ) - 2 * θ) - 2 * δ) := by
  let g4 := dev.pullbackMetric Φ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hsobj_pos : 0 < sobolevCurvConst4 Λ j := sobolevCurvConst4_pos hΛ j
  have hMe_pos : 0 < M_e := lt_of_lt_of_le zero_lt_one hM_e
  obtain ⟨C_j, hCj_nn, hgron⟩ := sliceCurvEnergy4_gronwall_le j
  let β : ℝ := - (j : ℝ) - (1 : ℝ) / 2 - 2 * θ
  have hβ1 : β + 1 = (1 : ℝ) / 2 - (j : ℝ) - 2 * θ := by dsimp [β]; ring
  have hβ_abs : (1 : ℝ) / 100 ≤ |β + 1| := by rwa [hβ1]
  let γ : ℝ := min 0 (β + 1)
  have hγ_np : γ ≤ 0 := min_le_left 0 (β + 1)
  let K_quad : ℝ := (j : ℝ) * (12 * sobolevCurvConst4 Λ j * M_e ^ 2)
  have hKq_nn : 0 ≤ K_quad := by
    dsimp [K_quad]
    exact mul_nonneg (Nat.cast_nonneg j)
      (mul_nonneg (mul_nonneg (by norm_num) (sobolevCurvConst4_pos hΛ j).le) (sq_nonneg M_e))
  let C_int_w : ℝ := (102 + C_sol) * (max R 1) ^ (max (β + 1) 0 + 1)
  let C_init : ℝ := (sliceCurvEnergy4 g4 j (-R) + 1) * R ^ (-γ + δ)
  let M_j : ℝ := max 1 (C_sol * R ^ δ * (C_init + (2 * Λ * C_j) * K_quad * C_int_w))
  refine ⟨M_j, le_max_left _ _, fun t ht₁ ht₂ => ?_⟩
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hτ_le_R : -t ≤ R := by linarith
  have hg := hgron dev hR hΛ W le_rfl ht₁ ht₂
  -- Bound the exponential integrating factor `exp(2 Λ (8 j + 18) ∫_{-R}^t H) ≤ C_sol * R^δ * (-t)^{-δ}`.
  obtain ⟨hH_c_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos hτ_le_R
  have hint_H_nn : 0 ≤ ∫ s in (-R)..t, windowDeformationMax4 dev Φ s :=
    intervalIntegral.integral_nonneg ht₁ fun s hs => hH_nn_full s ⟨hs.1, by simpa using hs.2⟩
  have hKj_le : 2 * Λ * (8 * (j : ℝ) + 18) ≤ K_amp := by
    have hj_r : (j : ℝ) ≤ 6 := Nat.cast_le.mpr hj_le6
    have h132 : 2 * Λ * (8 * (j : ℝ) + 18) ≤ 140 * Λ := by nlinarith
    exact le_trans h132 hK_amp
  have hexp_t : Real.exp ((2 * Λ * (8 * (j : ℝ) + 18)) *
        ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) ≤
      C_sol * R ^ δ * (-t) ^ (-δ) := by
    have h1 := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKj_le hint_H_nn))
      (hexp (-R) t le_rfl ht₁ ht₂)
    rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le, ← mul_assoc] at h1
    exact h1
  -- Pointwise bound on `∑_{i < j} sliceQuadCurvL24 g4 i (j - 1 - i) s` for `s ∈ [-R, t]`.
  have hQ_pw : ∀ s ∈ Icc (-R) t,
      (∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) ≤
        K_quad * ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β) := by
    intro s hs
    have hs_lt0 : s < 0 := lt_of_le_of_lt hs.2 ht₂
    have hs_ico : s ∈ Ico (-R) (0 : ℝ) := ⟨hs.1, hs_lt0⟩
    have hs_pos : 0 < -s := neg_pos.mpr hs_lt0
    have hterm : ∀ i ∈ Finset.range j,
        sliceQuadCurvL24 g4 i (j - 1 - i) s ≤
          (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
            ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β) := by
      intro i hi
      have hi_lt : i < j := Finset.mem_range.mp hi
      obtain ⟨hp2_le, hq_le⟩ := hcov i hi_lt
      let p := min i (j - 1 - i)
      let q := max i (j - 1 - i)
      have hp_le_j : p ≤ j := le_trans (min_le_left _ _) hi_lt.le
      have hpq_sum : p + q = j - 1 := by
        dsimp [p, q]
        rw [min_add_max]
        omega
      have hu_p := sobolev_curvMax_from_scaled_energies dev hΛ W (by linarith : 0 ≤ M_e) hs_ico
        (hw_prev p (by omega) s hs.1 hs_lt0)
        (hw_prev (p + 1) (by omega) s hs.1 hs_lt0)
        (hw_prev (p + 2) hp2_le s hs.1 hs_lt0)
      have hu_p' : sliceCurvMax4 g4 p s ≤
          (12 * sobolevCurvConst4 Λ j * M_e) *
            (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
            (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - θ) := by
        have hsob_m := sobolevCurvConst4_mono hΛ hp_le_j
        have hfac : 12 * sobolevCurvConst4 Λ p * M_e ≤ 12 * sobolevCurvConst4 Λ j * M_e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsob_m (by norm_num))
            (by linarith)
        exact le_trans hu_p
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (by positivity))
            (Real.rpow_nonneg hs_pos.le _))
      have hw_q := hw_prev q hq_le s hs.1 hs_lt0
      have hQ_im := sliceQuadCurvL24_le_min_max dev W i (j - 1 - i) hs_ico
      have hprod := mul_le_mul hu_p' hw_q (Real.sqrt_nonneg _) (by positivity)
      have hexp_eq : (- (p : ℝ) - (3 : ℝ) / 2 - θ) + (- (q : ℝ) - θ) = β := by
        have hpq_r : (p : ℝ) + (q : ℝ) = (j : ℝ) - 1 := by
          have h1 : ((p + q : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) := congrArg Nat.cast hpq_sum
          have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_pred (Nat.pos_of_ne_zero (by omega))
          push_cast at h1; linarith
        dsimp [β]; linarith
      have hrw : ((12 * sobolevCurvConst4 Λ j * M_e) *
            (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
            (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - θ)) * (M_e * (-s) ^ (- (q : ℝ) - θ)) =
          (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
            ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
              ((-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - θ) * (-s) ^ (- (q : ℝ) - θ))) := by ring
      rw [hrw, ← Real.rpow_add hs_pos, hexp_eq] at hprod
      exact le_trans hQ_im hprod
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hrw_k : (j : ℝ) * ((12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
          ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β)) =
        K_quad * ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β) := by
      dsimp [K_quad]; ring
    rwa [hrw_k] at hsum_le
  -- Integrate `hQ_pw` over `[-R, t]` using `weighted_deformSq_power_integral_le`.
  have hI_sub : Icc (-R) t ⊆ Icc (-R) (-(-t)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hQ_cont : ContinuousOn
      (fun s => ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) (Icc (-R) t) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_sliceQuadCurvL24 dev W i (j - 1 - i) hτ_pos hτ_le_R).mono hI_sub
  have hW_cont : ContinuousOn
      (fun s : ℝ => K_quad * ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β))
      (Icc (-R) t) := by
    have hHc : ContinuousOn (windowDeformationMax4 dev Φ) (Icc (-R) t) := hH_c_full.mono hI_sub
    have hrpc : ContinuousOn (fun s : ℝ => (-s) ^ β) (Icc (-R) t) :=
      (continuousOn_id.neg).rpow_const fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))
    exact continuousOn_const.mul
      ((continuousOn_const.add ((continuousOn_id.neg.pow 2).mul (hHc.pow 2))).mul hrpc)
  have hint_Q := intervalIntegral.integral_mono_on ht₁
    ((hQ_cont.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume))
    ((hW_cont.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume)) hQ_pw
  rw [intervalIntegral.integral_const_mul] at hint_Q
  have hw_int := weighted_deformSq_power_integral_le dev hR hδ0 hδ1 hε0 hε_le_δ hC_sol W hmom
    hβ_abs ht₁ ht₂
  have hint_Q2 : (∫ s in (-R)..t, ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) ≤
      K_quad * C_int_w * (-t) ^ (γ - δ) := by
    have hm := le_trans hint_Q (mul_le_mul_of_nonneg_left hw_int hKq_nn)
    have hrw : K_quad * ((102 + C_sol) * (max R 1) ^ (max (β + 1) 0 + 1) *
          (-t) ^ (min 0 (β + 1) - δ)) =
        K_quad * C_int_w * (-t) ^ (γ - δ) := by
      dsimp [C_int_w, γ]; ring
    rwa [hrw] at hm
  -- Convert initial slice `w_j(-R)` to `C_init * (-t) ^ (γ - δ)` via `rpow_le_rpow_of_le_radius`.
  have hinit_le : sliceCurvEnergy4 g4 j (-R) ≤ C_init * (-t) ^ (γ - δ) := by
    have h1 := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R (show γ - δ ≤ 0 by linarith)
    rw [Real.rpow_zero, zero_sub, neg_sub] at h1
    have hsub_eq : δ - γ = -γ + δ := by ring
    rw [hsub_eq] at h1
    have hwR_le : sliceCurvEnergy4 g4 j (-R) ≤ sliceCurvEnergy4 g4 j (-R) + 1 := by linarith
    have hm := mul_le_mul hwR_le h1 zero_le_one
      (by linarith [show 0 ≤ sliceCurvEnergy4 g4 j (-R) from Real.sqrt_nonneg _])
    rw [mul_one] at hm
    dsimp [C_init]
    linarith [show (sliceCurvEnergy4 g4 j (-R) + 1) * (R ^ (-γ + δ) * (-t) ^ (γ - δ)) =
      ((sliceCurvEnergy4 g4 j (-R) + 1) * R ^ (-γ + δ)) * (-t) ^ (γ - δ) by ring]
  have hinner_le : sliceCurvEnergy4 g4 j (-R) +
        (2 * Λ * C_j) * ∫ s in (-R)..t, ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s ≤
      (C_init + (2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ) := by
    have hm := mul_le_mul_of_nonneg_left hint_Q2 (by positivity : 0 ≤ 2 * Λ * C_j)
    linarith [hinit_le,
      show (2 * Λ * C_j) * (K_quad * C_int_w * (-t) ^ (γ - δ)) =
        ((2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ) by ring,
      show C_init * (-t) ^ (γ - δ) + ((2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ) =
        (C_init + (2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ) by ring]
  have htot := le_trans hg
    (mul_le_mul hexp_t hinner_le
      (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg ht₁ fun s _ =>
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))
      (by positivity))
  have hrpow_comb : (C_sol * R ^ δ * (-t) ^ (-δ)) *
        ((C_init + (2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ)) =
      (C_sol * R ^ δ * (C_init + (2 * Λ * C_j) * K_quad * C_int_w)) *
        (-t) ^ (min 0 ((1 : ℝ) / 2 - (j : ℝ) - 2 * θ) - 2 * δ) := by
    have hmul : (-t) ^ (-δ) * (-t) ^ (γ - δ) =
        (-t) ^ (min 0 ((1 : ℝ) / 2 - (j : ℝ) - 2 * θ) - 2 * δ) := by
      rw [← Real.rpow_add hτ_pos]
      congr 1; dsimp [γ]; rw [hβ1]; ring
    calc (C_sol * R ^ δ * (-t) ^ (-δ)) *
          ((C_init + (2 * Λ * C_j) * K_quad * C_int_w) * (-t) ^ (γ - δ))
        = (C_sol * R ^ δ * (C_init + (2 * Λ * C_j) * K_quad * C_int_w)) *
            ((-t) ^ (-δ) * (-t) ^ (γ - δ)) := by ring
      _ = _ := by rw [hmul]
  rw [hrpow_comb] at htot
  exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))

/-- Critical rank-`j` commuted energy step (`j = 2` or `j = 3`, `δ = 1 / 10000`) where the top
Sobolev term `k + 2 = j` (`k = j - 2`, `l = 1`) couples linearly back to `w_j(s)` with integrable
rate `(-s) ^ (-1 / 2 - 2 δ)`: solved via `integral_gronwall_const_le` on `z(t) = w_j(t) / F_H(t)`. -/
lemma rank_energy_step_critical {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ ε_low K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ (1 : ℝ) / 10000)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ ((1 : ℝ) / 10000))
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    {j : ℕ} (hj : j = 2 ∨ j = 3)
    {M_e C_w1 : ℝ} (hM_e : 1 ≤ M_e) (hC_w1 : 1 ≤ C_w1)
    (hw_prev : ∀ r < j, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) r s ≤
        M_e * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100))
    (hw1_sharp : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) 1 s ≤
        C_w1 * (-s) ^ (- (1 : ℝ) - 2 * ((1 : ℝ) / 10000))) :
    ∃ M_j : ℝ, 1 ≤ M_j ∧
      ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvEnergy4 (dev.pullbackMetric Φ) j t ≤
          M_j * (-t) ^ (- (j : ℝ) - (1 : ℝ) / 100) := by
  let g4 := dev.pullbackMetric Φ
  let δ : ℝ := (1 : ℝ) / 10000
  have hδ0 : 0 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ ≤ 1 := by dsimp [δ]; norm_num
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hsobj_pos : 0 < sobolevCurvConst4 Λ j := sobolevCurvConst4_pos hΛ j
  have hMe_pos : 0 < M_e := lt_of_lt_of_le zero_lt_one hM_e
  have hj_ge2 : 2 ≤ j := by rcases hj with rfl | rfl <;> omega
  have hj_le3 : j ≤ 3 := by rcases hj with rfl | rfl <;> omega
  obtain ⟨C_j, hCj_nn, hgron⟩ := sliceCurvEnergy4_gronwall_le j
  let β_src : ℝ := - (j : ℝ) - (1 : ℝ) / 2 - (2 : ℝ) / 100
  have hβ1_le : β_src + 1 ≤ -(1 : ℝ) / 100 := by
    have hj_r : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge2
    dsimp [β_src]; linarith
  have hβ1_np : β_src + 1 ≤ 0 := le_trans hβ1_le (by norm_num)
  have hβ_abs : (1 : ℝ) / 100 ≤ |β_src + 1| := by
    rw [abs_of_nonpos hβ1_np]; linarith
  let K_src : ℝ := (j : ℝ) * (12 * sobolevCurvConst4 Λ j * M_e ^ 2)
  let K_lin : ℝ := (j : ℝ) * (sobolevCurvConst4 Λ j * C_w1)
  have hKsrc_nn : 0 ≤ K_src := by
    dsimp [K_src]
    exact mul_nonneg (Nat.cast_nonneg j)
      (mul_nonneg (mul_nonneg (by norm_num) (sobolevCurvConst4_pos hΛ j).le) (sq_nonneg M_e))
  have hKlin_nn : 0 ≤ K_lin := by
    dsimp [K_lin]
    exact mul_nonneg (Nat.cast_nonneg j)
      (mul_nonneg (sobolevCurvConst4_pos hΛ j).le (by linarith))
  let K_α : ℝ := (2 * Λ * C_j) * K_lin * C_sol * R ^ δ
  have hKα_nn : 0 ≤ K_α :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hKlin_nn) (by linarith))
      (Real.rpow_nonneg hR.le _)
  let C_gron_exp : ℝ := Real.exp (K_α * (100 * (max R 1) ^ ((1 : ℝ) / 2 - 3 * δ)))
  let C_int_src : ℝ := (102 + C_sol) * (max R 1) ^ (1 : ℝ)
  let γ_raw : ℝ := β_src + 1 - δ
  have hγ_raw_np : γ_raw ≤ 0 := by linarith
  let C_init : ℝ := (sliceCurvEnergy4 g4 j (-R) + 1) * R ^ (-γ_raw)
  let C_pre : ℝ := C_sol * R ^ δ * C_gron_exp * (C_init + (2 * Λ * C_j) * K_src * C_int_src)
  have hCpre_nn : 0 ≤ C_pre := by
    dsimp [C_pre, C_gron_exp, C_init, C_int_src]
    have hwR_nn : 0 ≤ sliceCurvEnergy4 g4 j (-R) := Real.sqrt_nonneg _
    positivity
  have hexp_impr : - (j : ℝ) - (1 : ℝ) / 100 ≤ γ_raw - δ := by
    dsimp [γ_raw, β_src, δ]; linarith
  let M_j : ℝ := max 1 (C_pre * R ^ ((γ_raw - δ) - (- (j : ℝ) - (1 : ℝ) / 100)))
  refine ⟨M_j, le_max_left _ _, fun t₀ ht₀₁ ht₀₂ => ?_⟩
  have hτ₀_pos : 0 < -t₀ := neg_pos.mpr ht₀₂
  have hτ₀_le_R : -t₀ ≤ R := by linarith
  obtain ⟨hH_c_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hτ₀_pos hτ₀_le_R
  have hI_sub : Icc (-R) t₀ ⊆ Icc (-R) (-(-t₀)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hH_c : ContinuousOn (windowDeformationMax4 dev Φ) (Icc (-R) t₀) := hH_c_full.mono hI_sub
  let K₁ : ℝ := 2 * Λ * (8 * (j : ℝ) + 18)
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₁_le : K₁ ≤ K_amp := by
    have hj_r : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj_le3
    have h84 : K₁ ≤ 140 * Λ := by dsimp [K₁]; nlinarith
    exact le_trans h84 hK_amp
  let F_H : ℝ → ℝ := fun t => Real.exp (K₁ * ∫ s in (-R)..t, windowDeformationMax4 dev Φ s)
  have hFH_pos : ∀ t : ℝ, 0 < F_H t := fun _ => Real.exp_pos _
  have hFH_le : ∀ t ∈ Icc (-R) t₀, F_H t ≤ C_sol * R ^ δ * (-t) ^ (-δ) := by
    intro t ht
    have ht_lt0 : t < 0 := lt_of_le_of_lt ht.2 ht₀₂
    have ht_pos : 0 < -t := neg_pos.mpr ht_lt0
    have hint_nn : 0 ≤ ∫ s in (-R)..t, windowDeformationMax4 dev Φ s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs =>
        hH_nn_full s ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have h1 := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK₁_le hint_nn))
      (hexp (-R) t le_rfl ht.1 ht_lt0)
    rw [Real.div_rpow hR.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← mul_assoc] at h1
    exact h1
  have hFH_cont : ContinuousOn F_H (Icc (-R) t₀) := by
    let clampI : ℝ → ℝ := fun s => max (-R) (min s t₀)
    have hcl_c : Continuous clampI := continuous_const.max (continuous_id.min continuous_const)
    have hcl_m : ∀ s : ℝ, clampI s ∈ Icc (-R) t₀ := fun s =>
      ⟨le_max_left _ _, max_le ht₀₁ (min_le_right _ _)⟩
    have hcl_id : ∀ s ∈ Icc (-R) t₀, clampI s = s := fun s hs => by
      dsimp [clampI]; rw [min_eq_left hs.2, max_eq_right hs.1]
    let H_ext : ℝ → ℝ := fun s => windowDeformationMax4 dev Φ (clampI s)
    have hH_ext_c : Continuous H_ext := hH_c.comp_continuous hcl_c hcl_m
    have hI_c : Continuous (fun t => Real.exp (K₁ * ∫ s in (-R)..t, H_ext s)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t =>
          (intervalIntegral.integral_hasDerivAt_right
            (hH_ext_c.intervalIntegrable (μ := volume) (-R) t)
            (hH_ext_c.stronglyMeasurableAtFilter volume (nhds t))
            hH_ext_c.continuousAt).continuousAt))
    refine hI_c.continuousOn.congr fun t ht => ?_
    have heq_int : (∫ s in (-R)..t, H_ext s) = ∫ s in (-R)..t, windowDeformationMax4 dev Φ s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      dsimp [H_ext]; rw [hcl_id s ⟨hs.1, le_trans hs.2 ht.2⟩]
    dsimp [F_H]; rw [heq_int]
  -- Pointwise decomposition of `∑_{i < j} Q_{i, j - 1 - i}(s)` into source + linear `w_j(s)` term.
  let S_src : ℝ → ℝ := fun s =>
    K_src * ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β_src)
  let α_fn : ℝ → ℝ := fun s => K_α * (-s) ^ (-(1 : ℝ) / 2 - 3 * δ)
  have hS_src_cont : ContinuousOn S_src (Icc (-R) t₀) := by
    have hrpc : ContinuousOn (fun s : ℝ => (-s) ^ β_src) (Icc (-R) t₀) :=
      (continuousOn_id.neg).rpow_const fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))
    exact continuousOn_const.mul
      ((continuousOn_const.add ((continuousOn_id.neg.pow 2).mul (hH_c.pow 2))).mul hrpc)
  have hS_src_nn : ∀ s ∈ Icc (-R) t₀, 0 ≤ S_src s := fun s hs => by
    have hs_pos : 0 < -s := by linarith [hs.2, ht₀₂]
    dsimp [S_src]
    exact mul_nonneg hKsrc_nn (mul_nonneg (by positivity) (Real.rpow_nonneg hs_pos.le _))
  have hα_cont : ContinuousOn α_fn (Icc (-R) t₀) := by
    have hrpc : ContinuousOn (fun s : ℝ => (-s) ^ (-(1 : ℝ) / 2 - 3 * δ)) (Icc (-R) t₀) :=
      (continuousOn_id.neg).rpow_const fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))
    exact continuousOn_const.mul hrpc
  have hα_nn : ∀ s ∈ Icc (-R) t₀, 0 ≤ α_fn s := fun s hs => by
    have hs_pos : 0 < -s := by linarith [hs.2, ht₀₂]
    exact mul_nonneg hKα_nn (Real.rpow_nonneg hs_pos.le _)
  let z_fn : ℝ → ℝ := fun t => sliceCurvEnergy4 g4 j t / F_H t
  have hz_cont : ContinuousOn z_fn (Icc (-R) t₀) :=
    ((continuousOn_sliceCurvEnergy4 dev hΛ W j hτ₀_pos hτ₀_le_R).mono hI_sub).div
      hFH_cont (fun t _ => (hFH_pos t).ne')
  have hQ_pw : ∀ s ∈ Icc (-R) t₀,
      (2 * Λ * C_j) * (∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) ≤
        (2 * Λ * C_j) * S_src s + α_fn s * z_fn s := by
    intro s hs
    have hs_lt0 : s < 0 := lt_of_le_of_lt hs.2 ht₀₂
    have hs_ico : s ∈ Ico (-R) (0 : ℝ) := ⟨hs.1, hs_lt0⟩
    have hs_pos : 0 < -s := neg_pos.mpr hs_lt0
    have hterm : ∀ i ∈ Finset.range j,
        sliceQuadCurvL24 g4 i (j - 1 - i) s ≤
          (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
            ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β_src) +
          (sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ) *
            sliceCurvEnergy4 g4 j s := by
      intro i hi
      have hi_lt : i < j := Finset.mem_range.mp hi
      let p := min i (j - 1 - i)
      let q := max i (j - 1 - i)
      have hp_le_j : p ≤ j := le_trans (min_le_left _ _) hi_lt.le
      have hpq_sum : p + q = j - 1 := by dsimp [p, q]; rw [min_add_max]; omega
      have h2p_le : 2 * p ≤ j - 1 := by omega
      have hQ_im := sliceQuadCurvL24_le_min_max dev W i (j - 1 - i) hs_ico
      have hsob_m := sobolevCurvConst4_mono hΛ hp_le_j
      by_cases hp_top : p + 2 < j
      · have hq_lt : q < j := by dsimp [q]; omega
        have hu_p := sobolev_curvMax_from_scaled_energies dev hΛ W (by linarith : 0 ≤ M_e) hs_ico
          (hw_prev p (by omega) s hs.1 hs_lt0)
          (hw_prev (p + 1) (by omega) s hs.1 hs_lt0)
          (hw_prev (p + 2) hp_top s hs.1 hs_lt0)
        have hu_p' : sliceCurvMax4 g4 p s ≤
            (12 * sobolevCurvConst4 Λ j * M_e) *
              (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
              (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) :=
          le_trans hu_p
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsob_m (by norm_num)) (by linarith))
                (by positivity))
              (Real.rpow_nonneg hs_pos.le _))
        have hw_q := hw_prev q hq_lt s hs.1 hs_lt0
        have hprod := mul_le_mul hu_p' hw_q (Real.sqrt_nonneg _) (by positivity)
        have hexp_eq :
            (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) + (- (q : ℝ) - (1 : ℝ) / 100) = β_src := by
          have hpq_r : (p : ℝ) + (q : ℝ) = (j : ℝ) - 1 := by
            have h1 : ((p + q : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) := congrArg Nat.cast hpq_sum
            have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_pred (by omega)
            push_cast at h1; linarith
          dsimp [β_src]; linarith
        have hrw : ((12 * sobolevCurvConst4 Λ j * M_e) *
              (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
              (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100)) *
              (M_e * (-s) ^ (- (q : ℝ) - (1 : ℝ) / 100)) =
            (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
              ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
                ((-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) *
                  (-s) ^ (- (q : ℝ) - (1 : ℝ) / 100))) := by ring
        rw [hrw, ← Real.rpow_add hs_pos, hexp_eq] at hprod
        have hextra : 0 ≤ (sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ) *
            sliceCurvEnergy4 g4 j s :=
          mul_nonneg (mul_nonneg (mul_nonneg (sobolevCurvConst4_pos hΛ j).le (by linarith))
            (Real.rpow_nonneg hs_pos.le _)) (Real.sqrt_nonneg _)
        exact le_trans (le_trans hQ_im hprod) (le_add_of_nonneg_right hextra)
      · -- Since `2 * p ≤ j - 1` and `j ≤ 3`, `¬ (p + 2 < j)` forces `p + 2 = j` and `q = 1`!
        have hp2_eq : p + 2 = j := by omega
        have hq_eq1 : q = 1 := by omega
        have hu_p := sobolev_curvMax_split_top_energy dev hΛ W (by linarith : 0 ≤ M_e) hs_ico
          (hw_prev p (by omega) s hs.1 hs_lt0)
          (hw_prev (p + 1) (by omega) s hs.1 hs_lt0)
        rw [hp2_eq] at hu_p
        have hu_p' : sliceCurvMax4 g4 p s ≤
            (12 * sobolevCurvConst4 Λ j * M_e) *
              (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
              (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) +
            sobolevCurvConst4 Λ j * (-s) ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 j s := by
          have h1 : 8 * sobolevCurvConst4 Λ p * M_e ≤ 12 * sobolevCurvConst4 Λ j * M_e := by
            have hm := mul_le_mul (by norm_num : (8 : ℝ) ≤ 12) hsob_m
              (sobolevCurvConst4_pos hΛ p).le (by norm_num)
            exact mul_le_mul_of_nonneg_right hm (by linarith)
          exact le_trans hu_p (add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity))
              (Real.rpow_nonneg hs_pos.le _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsob_m (Real.rpow_nonneg hs_pos.le _))
              (Real.sqrt_nonneg _)))
        change sliceQuadCurvL24 g4 i (j - 1 - i) s ≤
          sliceCurvMax4 g4 p s * sliceCurvEnergy4 g4 q s at hQ_im
        rw [hq_eq1] at hQ_im
        have hmul_w1 := mul_le_mul_of_nonneg_right hu_p'
          (show 0 ≤ sliceCurvEnergy4 g4 1 s from Real.sqrt_nonneg _)
        rw [add_mul] at hmul_w1
        have hw1_a := hw_prev 1 (by omega) s hs.1 hs_lt0
        have hw1_b := hw1_sharp s hs.1 hs_lt0
        have hpart_a : ((12 * sobolevCurvConst4 Λ j * M_e) *
              (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
              (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100)) *
              sliceCurvEnergy4 g4 1 s ≤
            (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
              ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β_src) := by
          have hm := mul_le_mul_of_nonneg_left hw1_a
            (mul_nonneg (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hsobj_pos.le) hMe_pos.le)
              (by positivity : 0 ≤ 1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2))
              (Real.rpow_nonneg hs_pos.le (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100)))
          have hrw : ((12 * sobolevCurvConst4 Λ j * M_e) *
                (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
                (-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100)) *
                (M_e * (-s) ^ (- ((1 : ℕ) : ℝ) - (1 : ℝ) / 100)) =
              (12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
                ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
                  ((-s) ^ (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) *
                    (-s) ^ (- ((1 : ℕ) : ℝ) - (1 : ℝ) / 100))) := by ring
          rw [hrw, ← Real.rpow_add hs_pos] at hm
          have hexp_eq : (- (p : ℝ) - (3 : ℝ) / 2 - (1 : ℝ) / 100) +
              (- ((1 : ℕ) : ℝ) - (1 : ℝ) / 100) = β_src := by
            have hp_r : (p : ℝ) + 2 = (j : ℝ) := by exact_mod_cast hp2_eq
            dsimp [β_src]; push_cast; linarith
          rwa [hexp_eq] at hm
        have hpart_b : (sobolevCurvConst4 Λ j * (-s) ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 j s) *
              sliceCurvEnergy4 g4 1 s ≤
            (sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ) *
              sliceCurvEnergy4 g4 j s := by
          have hm := mul_le_mul_of_nonneg_left hw1_b
            (mul_nonneg (mul_nonneg hsobj_pos.le (Real.rpow_nonneg hs_pos.le ((1 : ℝ) / 2)))
              (show 0 ≤ sliceCurvEnergy4 g4 j s from Real.sqrt_nonneg _))
          have hrw : (sobolevCurvConst4 Λ j * (-s) ^ ((1 : ℝ) / 2) * sliceCurvEnergy4 g4 j s) *
                (C_w1 * (-s) ^ (- (1 : ℝ) - 2 * δ)) =
              (sobolevCurvConst4 Λ j * C_w1) *
                ((-s) ^ ((1 : ℝ) / 2) * (-s) ^ (- (1 : ℝ) - 2 * δ)) *
                sliceCurvEnergy4 g4 j s := by ring
          rw [hrw, ← Real.rpow_add hs_pos] at hm
          have hexp_eq : ((1 : ℝ) / 2) + (- (1 : ℝ) - 2 * δ) = -(1 : ℝ) / 2 - 2 * δ := by ring
          rwa [hexp_eq] at hm
        exact le_trans hQ_im (le_trans hmul_w1 (add_le_add hpart_a hpart_b))
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum_le
    -- Convert `w_j(s)` to `F_H(s) * z_fn(s) ≤ (C_sol * R^δ * (-s)^{-δ}) * z_fn(s)`.
    have hwj_eq : sliceCurvEnergy4 g4 j s = F_H s * z_fn s := by
      dsimp [z_fn]; exact (mul_div_cancel₀ _ (hFH_pos s).ne').symm
    have hz_s_nn : 0 ≤ z_fn s := div_nonneg (Real.sqrt_nonneg _) (hFH_pos s).le
    have hwj_le : sliceCurvEnergy4 g4 j s ≤ (C_sol * R ^ δ * (-s) ^ (-δ)) * z_fn s := by
      rw [hwj_eq]; exact mul_le_mul_of_nonneg_right (hFH_le s hs) hz_s_nn
    have hlin_le : (j : ℝ) * ((sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ) *
          sliceCurvEnergy4 g4 j s) ≤
        (K_lin * C_sol * R ^ δ * (-s) ^ (-(1 : ℝ) / 2 - 3 * δ)) * z_fn s := by
      have hfac_nn : 0 ≤ (j : ℝ) * ((sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ)) :=
        mul_nonneg (Nat.cast_nonneg j)
          (mul_nonneg (mul_nonneg hsobj_pos.le (by linarith)) (Real.rpow_nonneg hs_pos.le _))
      have hm := mul_le_mul_of_nonneg_left hwj_le hfac_nn
      have hrw : (j : ℝ) * ((sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ)) *
            ((C_sol * R ^ δ * (-s) ^ (-δ)) * z_fn s) =
          (K_lin * C_sol * R ^ δ * ((-s) ^ (-(1 : ℝ) / 2 - 2 * δ) * (-s) ^ (-δ))) * z_fn s := by
        dsimp [K_lin]; ring
      have hl : (j : ℝ) * ((sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ) *
            sliceCurvEnergy4 g4 j s) =
          (j : ℝ) * ((sobolevCurvConst4 Λ j * C_w1) * (-s) ^ (-(1 : ℝ) / 2 - 2 * δ)) *
            sliceCurvEnergy4 g4 j s := by ring
      rw [← hl] at hm
      rw [hrw, ← Real.rpow_add hs_pos] at hm
      have hexp_eq : (-(1 : ℝ) / 2 - 2 * δ) + (-δ) = -(1 : ℝ) / 2 - 3 * δ := by ring
      rwa [hexp_eq] at hm
    have hm_tot := mul_le_mul_of_nonneg_left
      (le_trans hsum_le (add_le_add le_rfl hlin_le)) (by positivity : 0 ≤ 2 * Λ * C_j)
    have hrhs_eq : (2 * Λ * C_j) *
          ((j : ℝ) * ((12 * sobolevCurvConst4 Λ j * M_e ^ 2) *
              ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β_src)) +
            (K_lin * C_sol * R ^ δ * (-s) ^ (-(1 : ℝ) / 2 - 3 * δ)) * z_fn s) =
        (2 * Λ * C_j) * S_src s + α_fn s * z_fn s := by
      dsimp [S_src, K_src, α_fn, K_α]; ring
    rwa [hrhs_eq] at hm_tot
  -- Apply `integral_gronwall_const_le` to `z_fn` on `[-R, t₀]` with constant source `M₀`.
  let M₀ : ℝ := sliceCurvEnergy4 g4 j (-R) + (2 * Λ * C_j) * ∫ s in (-R)..t₀, S_src s
  have hz_gron_hyp : ∀ t ∈ Icc (-R) t₀, z_fn t ≤ M₀ + ∫ s in (-R)..t, α_fn s * z_fn s := by
    intro t ht
    have ht_lt0 : t < 0 := lt_of_le_of_lt ht.2 ht₀₂
    have hg := hgron dev hR hΛ W le_rfl ht.1 ht_lt0
    have hdiv : z_fn t ≤ sliceCurvEnergy4 g4 j (-R) +
        (2 * Λ * C_j) * ∫ s in (-R)..t, ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s := by
      dsimp [z_fn]
      rw [div_le_iff₀ (hFH_pos t), mul_comm]
      exact hg
    rw [← intervalIntegral.integral_const_mul] at hdiv
    have hQ_c : ContinuousOn
        (fun s => (2 * Λ * C_j) * ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s)
        (Icc (-R) t) :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_sliceQuadCurvL24 dev W i (j - 1 - i) hτ₀_pos hτ₀_le_R).mono
          (fun s hs => hI_sub ⟨hs.1, le_trans hs.2 ht.2⟩))
    have hi_lhs := (hQ_c.mono (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable (μ := volume)
    have hi_src_t : IntervalIntegrable (fun s => (2 * Λ * C_j) * S_src s) volume (-R) t :=
      (((continuousOn_const (c := 2 * Λ * C_j)).mul hS_src_cont).mono
        (by rw [Set.uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable
        (μ := volume)
    have hi_az_t : IntervalIntegrable (fun s => α_fn s * z_fn s) volume (-R) t :=
      ((hα_cont.mul hz_cont).mono
        (by rw [Set.uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable
        (μ := volume)
    have hint_mono := intervalIntegral.integral_mono_on ht.1 hi_lhs (hi_src_t.add hi_az_t)
      (fun s hs => hQ_pw s ⟨hs.1, le_trans hs.2 ht.2⟩)
    change (∫ s in (-R)..t, (2 * Λ * C_j) * ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) ≤
      ∫ s in (-R)..t, ((2 * Λ * C_j) * S_src s + α_fn s * z_fn s) at hint_mono
    rw [intervalIntegral.integral_add hi_src_t hi_az_t,
        intervalIntegral.integral_const_mul (2 * Λ * C_j) S_src] at hint_mono
    have hsrc_mono : (∫ s in (-R)..t, S_src s) ≤ ∫ s in (-R)..t₀, S_src s := by
      have hi1 := (hS_src_cont.mono
        (by rw [Set.uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable
        (μ := volume)
      have hi2 := (hS_src_cont.mono
        (by rw [Set.uIcc_of_le ht.2]; exact fun s hs => ⟨le_trans ht.1 hs.1, hs.2⟩)).intervalIntegrable
        (μ := volume)
      have hadj := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hrest_nn : 0 ≤ ∫ s in t..t₀, S_src s :=
        intervalIntegral.integral_nonneg ht.2 fun s hs =>
          hS_src_nn s ⟨le_trans ht.1 hs.1, hs.2⟩
      linarith
    have hm_src := mul_le_mul_of_nonneg_left hsrc_mono (by positivity : 0 ≤ 2 * Λ * C_j)
    dsimp [M₀]
    linarith
  have hz_t0 := integral_gronwall_const_le ht₀₁ hz_cont hα_cont hα_nn hz_gron_hyp
  -- Bound `exp(∫_{-R}^{t₀} α_fn) ≤ C_gron_exp`.
  have hexp_α_le : Real.exp (∫ s in (-R)..t₀, α_fn s) ≤ C_gron_exp := by
    dsimp [α_fn, C_gron_exp]
    rw [intervalIntegral.integral_const_mul]
    have hgap_α : (1 : ℝ) / 100 ≤ |(-(1 : ℝ) / 2 - 3 * δ) + 1| := by
      dsimp [δ]; norm_num
    have hint_α := neg_time_rpow_integral_le hR ht₀₁ ht₀₂ hgap_α
    have hpos_α : 0 ≤ (-(1 : ℝ) / 2 - 3 * δ) + 1 := by dsimp [δ]; norm_num
    rw [max_eq_left hpos_α, min_eq_left hpos_α, Real.rpow_zero, mul_one] at hint_α
    have hexp_eq : (-(1 : ℝ) / 2 - 3 * δ) + 1 = (1 : ℝ) / 2 - 3 * δ := by ring
    rw [hexp_eq] at hint_α
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_α hKα_nn)
  -- Bound `M₀ ≤ (C_init + (2 * Λ * C_j) * K_src * C_int_src) * (-t₀) ^ γ_raw`.
  have hM₀_le : M₀ ≤ (C_init + (2 * Λ * C_j) * K_src * C_int_src) * (-t₀) ^ γ_raw := by
    dsimp [M₀, S_src]
    rw [intervalIntegral.integral_const_mul]
    have hw_int := weighted_deformSq_power_integral_le dev hR hδ0 hδ1 hε0 hε_le_δ hC_sol W hmom
      hβ_abs ht₀₁ ht₀₂
    rw [max_eq_right hβ1_np, min_eq_right hβ1_np, zero_add] at hw_int
    have hsrc_le : (2 * Λ * C_j) * (K_src *
          ∫ s in (-R)..t₀, (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β_src) ≤
        ((2 * Λ * C_j) * K_src * C_int_src) * (-t₀) ^ γ_raw := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw_int hKsrc_nn) (by positivity : 0 ≤ 2 * Λ * C_j)
      dsimp [C_int_src, γ_raw] at hm ⊢
      linarith [hm, show (2 * Λ * C_j) * (K_src *
            ((102 + C_sol) * (max R 1) ^ (1 : ℝ) * (-t₀) ^ (β_src + 1 - δ))) =
          ((2 * Λ * C_j) * K_src * ((102 + C_sol) * (max R 1) ^ (1 : ℝ))) *
            (-t₀) ^ (β_src + 1 - δ) by ring]
    have hinit_le : sliceCurvEnergy4 g4 j (-R) ≤ C_init * (-t₀) ^ γ_raw := by
      have h1 := rpow_le_rpow_of_le_radius hτ₀_pos hτ₀_le_R hγ_raw_np
      rw [Real.rpow_zero, zero_sub] at h1
      have hwR_le : sliceCurvEnergy4 g4 j (-R) ≤ sliceCurvEnergy4 g4 j (-R) + 1 := by linarith
      have hm := mul_le_mul hwR_le h1 zero_le_one
        (by linarith [show 0 ≤ sliceCurvEnergy4 g4 j (-R) from Real.sqrt_nonneg _])
      rw [mul_one] at hm
      dsimp [C_init]
      linarith [show (sliceCurvEnergy4 g4 j (-R) + 1) * (R ^ (-γ_raw) * (-t₀) ^ γ_raw) =
        ((sliceCurvEnergy4 g4 j (-R) + 1) * R ^ (-γ_raw)) * (-t₀) ^ γ_raw by ring]
    linarith
  -- Multiply back by `F_H t₀ ≤ C_sol * R^δ * (-t₀)^{-δ}` and adjust exponent via `rpow_le_rpow_of_le_radius`.
  have hM₀_nn : 0 ≤ M₀ :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht₀₁ fun s hs => hS_src_nn s hs))
  have hzt0_le : z_fn t₀ ≤
      C_gron_exp * ((C_init + (2 * Λ * C_j) * K_src * C_int_src) * (-t₀) ^ γ_raw) :=
    le_trans hz_t0 (mul_le_mul hexp_α_le hM₀_le hM₀_nn (by dsimp [C_gron_exp]; positivity))
  have hw_eq : sliceCurvEnergy4 g4 j t₀ = F_H t₀ * z_fn t₀ := by
    dsimp [z_fn]; exact (mul_div_cancel₀ _ (hFH_pos t₀).ne').symm
  have hw_raw : sliceCurvEnergy4 g4 j t₀ ≤ C_pre * (-t₀) ^ (γ_raw - δ) := by
    rw [hw_eq]
    have hm := mul_le_mul (hFH_le t₀ ⟨ht₀₁, le_rfl⟩) hzt0_le
      (div_nonneg (Real.sqrt_nonneg _) (hFH_pos t₀).le) (by positivity)
    have hrw : (C_sol * R ^ δ * (-t₀) ^ (-δ)) *
          (C_gron_exp * ((C_init + (2 * Λ * C_j) * K_src * C_int_src) * (-t₀) ^ γ_raw)) =
        C_pre * ((-t₀) ^ (-δ) * (-t₀) ^ γ_raw) := by
      dsimp [C_pre]; ring
    rw [hrw, ← Real.rpow_add hτ₀_pos] at hm
    have hexp_eq : -δ + γ_raw = γ_raw - δ := by ring
    rwa [hexp_eq] at hm
  have hrpow_shift := rpow_le_rpow_of_le_radius hτ₀_pos hτ₀_le_R hexp_impr
  have hm_shift := le_trans hw_raw (mul_le_mul_of_nonneg_left hrpow_shift hCpre_nn)
  rw [← mul_assoc] at hm_shift
  exact le_trans hm_shift
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ₀_pos.le _))

/-- Pointwise rank-descent from a weighted deformation-squared bound
`u_{i+1}(s) ≤ M * (1 + (-s)² H(s)²) * (-s) ^ β` (`i ≤ 3`, `β + 1 ≤ -1 / 100`):
eliminates the `(1 + (-s)² H(s)²)` weight and gives `u_i(t) ≤ M_new * (-t) ^ (β + 1 - 2 * δ)`. -/
lemma sliceCurvMax4_descent_weighted_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ δ ε_low K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ δ)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ δ)
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    {i : ℕ} (hi_le3 : i ≤ 3) {β M_u : ℝ} (hM_u : 0 ≤ M_u)
    (hβ1_le : β + 1 ≤ -(1 : ℝ) / 100)
    (hu_next : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvMax4 (dev.pullbackMetric Φ) (i + 1) s ≤
        M_u * (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β) :
    ∃ M_i : ℝ, 1 ≤ M_i ∧
      ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvMax4 (dev.pullbackMetric Φ) i t ≤ M_i * (-t) ^ (β + 1 - 2 * δ) := by
  let g4 := dev.pullbackMetric Φ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hβ1_np : β + 1 ≤ 0 := le_trans hβ1_le (by norm_num)
  have hβ_abs : (1 : ℝ) / 100 ≤ |β + 1| := by rw [abs_of_nonpos hβ1_np]; linarith
  let C_w : ℝ := (102 + C_sol) * (max R 1) ^ (1 : ℝ)
  let C_init : ℝ := (sliceCurvMax4 g4 i (-R) + 1) * R ^ (-(β + 1 - δ))
  let M_i : ℝ := max 1 (C_sol * R ^ δ * (C_init + Λ * M_u * C_w))
  refine ⟨M_i, le_max_left _ _, fun t ht₁ ht₂ => ?_⟩
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hτ_le_R : -t ≤ R := by linarith
  have hdesc := sliceCurvMax4_descent_le dev hR hΛ W i ⟨ht₁, ht₂⟩
  obtain ⟨hH_c_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos hτ_le_R
  have hI_sub : Icc (-R) t ⊆ Icc (-R) (-(-t)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hint_H_nn : 0 ≤ ∫ s in (-R)..t, windowDeformationMax4 dev Φ s :=
    intervalIntegral.integral_nonneg ht₁ fun s hs => hH_nn_full s (hI_sub hs)
  have hKi_le : (2 * (i : ℝ) + 8) * Λ ≤ K_amp := by
    have hi_r : (i : ℝ) ≤ 3 := Nat.cast_le.mpr hi_le3
    exact le_trans (by nlinarith : (2 * (i : ℝ) + 8) * Λ ≤ 140 * Λ) hK_amp
  have hexp_t : Real.exp (((2 * (i : ℝ) + 8) * Λ) *
        ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) ≤
      C_sol * R ^ δ * (-t) ^ (-δ) := by
    have h1 := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKi_le hint_H_nn))
      (hexp (-R) t le_rfl ht₁ ht₂)
    rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le, ← mul_assoc] at h1
    exact h1
  have hu1_c : ContinuousOn (sliceCurvMax4 g4 (i + 1)) (Icc (-R) t) :=
    (continuousOn_sliceCurvMax4 dev W (i + 1) hτ_pos hτ_le_R).mono hI_sub
  have hrhs_c : ContinuousOn
      (fun s : ℝ => M_u * ((1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) * (-s) ^ β))
      (Icc (-R) t) := by
    have hHc := hH_c_full.mono hI_sub
    have hrpc : ContinuousOn (fun s : ℝ => (-s) ^ β) (Icc (-R) t) :=
      (continuousOn_id.neg).rpow_const fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))
    exact continuousOn_const.mul
      ((continuousOn_const.add ((continuousOn_id.neg.pow 2).mul (hHc.pow 2))).mul hrpc)
  have hint_u := intervalIntegral.integral_mono_on ht₁
    ((hu1_c.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume))
    ((hrhs_c.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume))
    (fun s hs => by
      have h1 := hu_next s hs.1 (lt_of_le_of_lt hs.2 ht₂)
      rwa [mul_assoc] at h1)
  rw [intervalIntegral.integral_const_mul] at hint_u
  have hw_int := weighted_deformSq_power_integral_le dev hR hδ0 hδ1 hε0 hε_le_δ hC_sol W hmom
    hβ_abs ht₁ ht₂
  rw [max_eq_right hβ1_np, min_eq_right hβ1_np, zero_add] at hw_int
  have hint_u2 : (∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s) ≤
      M_u * C_w * (-t) ^ (β + 1 - δ) := by
    have hm := le_trans hint_u (mul_le_mul_of_nonneg_left hw_int hM_u)
    dsimp [C_w]; linarith [hm,
      show M_u * ((102 + C_sol) * (max R 1) ^ (1 : ℝ) * (-t) ^ (β + 1 - δ)) =
        M_u * ((102 + C_sol) * (max R 1) ^ (1 : ℝ)) * (-t) ^ (β + 1 - δ) by ring]
  have hinit_le : sliceCurvMax4 g4 i (-R) ≤ C_init * (-t) ^ (β + 1 - δ) := by
    have h1 := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R (show β + 1 - δ ≤ 0 by linarith)
    rw [Real.rpow_zero, zero_sub] at h1
    have huR_nn : 0 ≤ sliceCurvMax4 g4 i (-R) := sliceCurvMax4_nonneg dev W i ⟨le_rfl, neg_lt_zero.mpr hR⟩
    have hm := mul_le_mul (show sliceCurvMax4 g4 i (-R) ≤ sliceCurvMax4 g4 i (-R) + 1 by linarith)
      h1 zero_le_one (by linarith)
    rw [mul_one] at hm
    dsimp [C_init]
    linarith [show (sliceCurvMax4 g4 i (-R) + 1) * (R ^ (-(β + 1 - δ)) * (-t) ^ (β + 1 - δ)) =
      ((sliceCurvMax4 g4 i (-R) + 1) * R ^ (-(β + 1 - δ))) * (-t) ^ (β + 1 - δ) by ring]
  have hinner_le : sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s ≤
      (C_init + Λ * M_u * C_w) * (-t) ^ (β + 1 - δ) := by
    have hm := mul_le_mul_of_nonneg_left hint_u2 hΛ_pos.le
    linarith [hinit_le,
      show Λ * (M_u * C_w * (-t) ^ (β + 1 - δ)) = (Λ * M_u * C_w) * (-t) ^ (β + 1 - δ) by ring,
      show C_init * (-t) ^ (β + 1 - δ) + (Λ * M_u * C_w) * (-t) ^ (β + 1 - δ) =
        (C_init + Λ * M_u * C_w) * (-t) ^ (β + 1 - δ) by ring]
  have hinner_nn : 0 ≤ sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s :=
    add_nonneg (sliceCurvMax4_nonneg dev W i ⟨le_rfl, neg_lt_zero.mpr hR⟩)
      (mul_nonneg hΛ_pos.le
        (intervalIntegral.integral_nonneg ht₁ fun s hs =>
          sliceCurvMax4_nonneg dev W (i + 1) ⟨hs.1, lt_of_le_of_lt hs.2 ht₂⟩))
  have htot := le_trans hdesc (mul_le_mul hexp_t hinner_le hinner_nn (by positivity))
  have hrpow_comb : (C_sol * R ^ δ * (-t) ^ (-δ)) *
        ((C_init + Λ * M_u * C_w) * (-t) ^ (β + 1 - δ)) =
      (C_sol * R ^ δ * (C_init + Λ * M_u * C_w)) * (-t) ^ (β + 1 - 2 * δ) := by
    have hmul : (-t) ^ (-δ) * (-t) ^ (β + 1 - δ) = (-t) ^ (β + 1 - 2 * δ) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    calc (C_sol * R ^ δ * (-t) ^ (-δ)) * ((C_init + Λ * M_u * C_w) * (-t) ^ (β + 1 - δ))
        = (C_sol * R ^ δ * (C_init + Λ * M_u * C_w)) * ((-t) ^ (-δ) * (-t) ^ (β + 1 - δ)) := by ring
      _ = _ := by rw [hmul]
  rw [hrpow_comb] at htot
  exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))

/-- Pointwise rank-descent from a pure negative-time power bound `u_{i+1}(s) ≤ M * (-s) ^ β`
(`i ≤ 3`, `|β + 1| ≥ 1 / 100`): gives `u_i(t) ≤ M_new * (-t) ^ (min 0 (β + 1) - δ)`. -/
lemma sliceCurvMax4_descent_rpow_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ δ K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ) (_hδ0 : 0 < δ)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ δ)
    {i : ℕ} (hi_le3 : i ≤ 3) {β M_u : ℝ} (hM_u : 0 ≤ M_u)
    (hβ_abs : (1 : ℝ) / 100 ≤ |β + 1|)
    (hu_next : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvMax4 (dev.pullbackMetric Φ) (i + 1) s ≤ M_u * (-s) ^ β) :
    ∃ M_i : ℝ, 1 ≤ M_i ∧
      ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvMax4 (dev.pullbackMetric Φ) i t ≤ M_i * (-t) ^ (min 0 (β + 1) - δ) := by
  let g4 := dev.pullbackMetric Φ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  let γ : ℝ := min 0 (β + 1)
  have hγ_np : γ ≤ 0 := min_le_left 0 (β + 1)
  let C_p : ℝ := 100 * (max R 1) ^ (max (β + 1) 0)
  let C_init : ℝ := (sliceCurvMax4 g4 i (-R) + 1) * R ^ (-γ)
  let M_i : ℝ := max 1 (C_sol * R ^ δ * (C_init + Λ * M_u * C_p))
  refine ⟨M_i, le_max_left _ _, fun t ht₁ ht₂ => ?_⟩
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hτ_le_R : -t ≤ R := by linarith
  have hdesc := sliceCurvMax4_descent_le dev hR hΛ W i ⟨ht₁, ht₂⟩
  obtain ⟨_, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos hτ_le_R
  have hI_sub : Icc (-R) t ⊆ Icc (-R) (-(-t)) := fun s hs => ⟨hs.1, by simpa using hs.2⟩
  have hint_H_nn : 0 ≤ ∫ s in (-R)..t, windowDeformationMax4 dev Φ s :=
    intervalIntegral.integral_nonneg ht₁ fun s hs => hH_nn_full s (hI_sub hs)
  have hKi_le : (2 * (i : ℝ) + 8) * Λ ≤ K_amp := by
    have hi_r : (i : ℝ) ≤ 3 := Nat.cast_le.mpr hi_le3
    exact le_trans (by nlinarith : (2 * (i : ℝ) + 8) * Λ ≤ 140 * Λ) hK_amp
  have hexp_t : Real.exp (((2 * (i : ℝ) + 8) * Λ) *
        ∫ s in (-R)..t, windowDeformationMax4 dev Φ s) ≤
      C_sol * R ^ δ * (-t) ^ (-δ) := by
    have h1 := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKi_le hint_H_nn))
      (hexp (-R) t le_rfl ht₁ ht₂)
    rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le, ← mul_assoc] at h1
    exact h1
  have hu1_c : ContinuousOn (sliceCurvMax4 g4 (i + 1)) (Icc (-R) t) :=
    (continuousOn_sliceCurvMax4 dev W (i + 1) hτ_pos hτ_le_R).mono hI_sub
  have hrp_c : ContinuousOn (fun s : ℝ => M_u * (-s) ^ β) (Icc (-R) t) :=
    continuousOn_const.mul ((continuousOn_id.neg).rpow_const fun s hs =>
      Or.inl (ne_of_gt (by dsimp; linarith [hs.2])))
  have hint_u := intervalIntegral.integral_mono_on ht₁
    ((hu1_c.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume))
    ((hrp_c.mono (by rw [Set.uIcc_of_le ht₁])).intervalIntegrable (μ := volume))
    (fun s hs => hu_next s hs.1 (lt_of_le_of_lt hs.2 ht₂))
  rw [intervalIntegral.integral_const_mul] at hint_u
  have hp_int := neg_time_rpow_integral_le hR ht₁ ht₂ hβ_abs
  have hint_u2 : (∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s) ≤ M_u * C_p * (-t) ^ γ := by
    have hm := le_trans hint_u (mul_le_mul_of_nonneg_left hp_int hM_u)
    dsimp [C_p, γ]; linarith [hm,
      show M_u * (100 * (max R 1) ^ (max (β + 1) 0) * (-t) ^ (min 0 (β + 1))) =
        M_u * (100 * (max R 1) ^ (max (β + 1) 0)) * (-t) ^ (min 0 (β + 1)) by ring]
  have hinit_le : sliceCurvMax4 g4 i (-R) ≤ C_init * (-t) ^ γ := by
    have h1 := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R hγ_np
    rw [Real.rpow_zero, zero_sub] at h1
    have huR_nn : 0 ≤ sliceCurvMax4 g4 i (-R) := sliceCurvMax4_nonneg dev W i ⟨le_rfl, neg_lt_zero.mpr hR⟩
    have hm := mul_le_mul (show sliceCurvMax4 g4 i (-R) ≤ sliceCurvMax4 g4 i (-R) + 1 by linarith)
      h1 zero_le_one (by linarith)
    rw [mul_one] at hm
    dsimp [C_init]
    linarith [show (sliceCurvMax4 g4 i (-R) + 1) * (R ^ (-γ) * (-t) ^ γ) =
      ((sliceCurvMax4 g4 i (-R) + 1) * R ^ (-γ)) * (-t) ^ γ by ring]
  have hinner_le : sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s ≤
      (C_init + Λ * M_u * C_p) * (-t) ^ γ := by
    have hm := mul_le_mul_of_nonneg_left hint_u2 hΛ_pos.le
    linarith [hinit_le,
      show Λ * (M_u * C_p * (-t) ^ γ) = (Λ * M_u * C_p) * (-t) ^ γ by ring,
      show C_init * (-t) ^ γ + (Λ * M_u * C_p) * (-t) ^ γ =
        (C_init + Λ * M_u * C_p) * (-t) ^ γ by ring]
  have hinner_nn : 0 ≤ sliceCurvMax4 g4 i (-R) + Λ * ∫ s in (-R)..t, sliceCurvMax4 g4 (i + 1) s :=
    add_nonneg (sliceCurvMax4_nonneg dev W i ⟨le_rfl, neg_lt_zero.mpr hR⟩)
      (mul_nonneg hΛ_pos.le
        (intervalIntegral.integral_nonneg ht₁ fun s hs =>
          sliceCurvMax4_nonneg dev W (i + 1) ⟨hs.1, lt_of_le_of_lt hs.2 ht₂⟩))
  have htot := le_trans hdesc (mul_le_mul hexp_t hinner_le hinner_nn (by positivity))
  have hrpow_comb : (C_sol * R ^ δ * (-t) ^ (-δ)) * ((C_init + Λ * M_u * C_p) * (-t) ^ γ) =
      (C_sol * R ^ δ * (C_init + Λ * M_u * C_p)) * (-t) ^ (min 0 (β + 1) - δ) := by
    have hmul : (-t) ^ (-δ) * (-t) ^ γ = (-t) ^ (min 0 (β + 1) - δ) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; dsimp [γ]; ring
    calc (C_sol * R ^ δ * (-t) ^ (-δ)) * ((C_init + Λ * M_u * C_p) * (-t) ^ γ)
        = (C_sol * R ^ δ * (C_init + Λ * M_u * C_p)) * ((-t) ^ (-δ) * (-t) ^ γ) := by ring
      _ = _ := by rw [hmul]
  rw [hrpow_comb] at htot
  exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))

/-- Shrinking-ball volume upgrade from pointwise curvature bound `u_i(t) ≤ M_u * (-t) ^ α` to
slice energy decay `w_i(t) ≤ M_w * (-t) ^ β` whenever `β ≤ 3 / 2 + α`. -/
lemma sliceCurvEnergy4_from_curvMax_rpow_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {i : ℕ} {α β M_u : ℝ} (hM_u : 0 ≤ M_u) (hβα : β ≤ (3 : ℝ) / 2 + α)
    (hu : ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvMax4 (dev.pullbackMetric Φ) i t ≤ M_u * (-t) ^ α) :
    ∃ M_w : ℝ, 1 ≤ M_w ∧
      ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvEnergy4 (dev.pullbackMetric Φ) i t ≤ M_w * (-t) ^ β := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  let K_v : ℝ := Real.sqrt unitClosedBallVol3 * Λ
  have hKv_nn : 0 ≤ K_v := mul_nonneg (Real.sqrt_nonneg _) hΛ_pos.le
  let M_w : ℝ := max 1 (K_v * M_u * R ^ (((3 : ℝ) / 2 + α) - β))
  refine ⟨M_w, le_max_left _ _, fun t ht₁ ht₂ => ?_⟩
  have hτ_pos : 0 < -t := neg_pos.mpr ht₂
  have hτ_le_R : -t ≤ R := by linarith
  have hvol := sliceCurvEnergy4_le_vol_mul_sliceCurvMax4 dev hΛ W i ⟨ht₁, ht₂⟩
  have h32 : (-t) * Real.sqrt (-t) = (-t) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hτ_pos.le (by norm_num)]
    norm_num
  change sliceCurvEnergy4 (dev.pullbackMetric Φ) i t ≤
    K_v * ((-t) * Real.sqrt (-t)) * sliceCurvMax4 (dev.pullbackMetric Φ) i t at hvol
  rw [h32] at hvol
  have hm1 := le_trans hvol
    (mul_le_mul_of_nonneg_left (hu t ht₁ ht₂)
      (mul_nonneg hKv_nn (Real.rpow_nonneg hτ_pos.le _)))
  have hrw : K_v * (-t) ^ ((3 : ℝ) / 2) * (M_u * (-t) ^ α) =
      (K_v * M_u) * ((-t) ^ ((3 : ℝ) / 2) * (-t) ^ α) := by ring
  rw [hrw, ← Real.rpow_add hτ_pos] at hm1
  have hm2 := le_trans hm1
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_radius hτ_pos hτ_le_R hβα)
      (mul_nonneg hKv_nn hM_u))
  rw [← mul_assoc] at hm2
  exact le_trans hm2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))

/-- Simultaneous 6-rank energy upgrade pass: from `w_r(s) ≤ M_e * (-s) ^ (3 / 2 - r - b)` for all
`r ≤ 6`, setting `c = 2 * b - 2`, if `|3 / 2 - j - c| ≥ 1 / 100` for every `1 ≤ j ≤ 6`, then
there exists `M_pass ≥ 1` such that for all `1 ≤ j ≤ 6` and `t ∈ [-R, 0)`,
`w_j(t) ≤ M_pass * (-t) ^ (min 0 (3 / 2 - j - c) - 2 * δ)`. -/
lemma bootstrap_energy_pass_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ δ ε_low K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ δ)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ δ)
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    {b M_e : ℝ} (hM_e : 1 ≤ M_e)
    (hgap : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      (1 : ℝ) / 100 ≤ |(3 : ℝ) / 2 - (j : ℝ) - (2 * b - 2)|)
    (hw_in : ∀ r ≤ 6, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) r s ≤
        M_e * (-s) ^ ((3 : ℝ) / 2 - (r : ℝ) - b)) :
    ∃ M_pass : ℝ, 1 ≤ M_pass ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvEnergy4 (dev.pullbackMetric Φ) j t ≤
          M_pass * (-t) ^ (min 0 ((3 : ℝ) / 2 - (j : ℝ) - (2 * b - 2)) - 2 * δ) := by
  let θ : ℝ := b - (3 : ℝ) / 2
  have hw_θ : ∀ r ≤ 6, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) r s ≤ M_e * (-s) ^ (- (r : ℝ) - θ) := by
    intro r hr s hs₁ hs₂
    have h := hw_in r hr s hs₁ hs₂
    have hexp_eq : (3 : ℝ) / 2 - (r : ℝ) - b = - (r : ℝ) - θ := by dsimp [θ]; ring
    rwa [hexp_eq] at h
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      ∃ M_j : ℝ, 1 ≤ M_j ∧
        ∀ t : ℝ, -R ≤ t → t < 0 →
          sliceCurvEnergy4 (dev.pullbackMetric Φ) j t ≤
            M_j * (-t) ^ (min 0 ((3 : ℝ) / 2 - (j : ℝ) - (2 * b - 2)) - 2 * δ) := by
    intro j hj1 hj6
    have hcov : ∀ i < j, min i (j - 1 - i) + 2 ≤ 6 ∧ max i (j - 1 - i) ≤ 6 := by
      intro i hi
      have hsum : min i (j - 1 - i) + max i (j - 1 - i) = j - 1 := by rw [min_add_max]; omega
      have hle : min i (j - 1 - i) ≤ max i (j - 1 - i) := min_le_max
      omega
    have hexp_id : (1 : ℝ) / 2 - (j : ℝ) - 2 * θ = (3 : ℝ) / 2 - (j : ℝ) - (2 * b - 2) := by
      dsimp [θ]; ring
    have hg_j : (1 : ℝ) / 100 ≤ |(1 : ℝ) / 2 - (j : ℝ) - 2 * θ| := by
      rw [hexp_id]; exact hgap j hj1 hj6
    obtain ⟨M_j, hMj1, hMj⟩ := rank_energy_step_subcritical dev hR hΛ hδ0 hδ1 hε0 hε_le_δ
      hK_amp hC_sol W hexp hmom hj6 hcov hM_e hg_j hw_θ
    refine ⟨M_j, hMj1, fun t ht₁ ht₂ => ?_⟩
    have h := hMj t ht₁ ht₂
    rwa [hexp_id] at h
  obtain ⟨M1, hM1_1, hM1⟩ := hstep 1 (by omega) (by omega)
  obtain ⟨M2, hM2_1, hM2⟩ := hstep 2 (by omega) (by omega)
  obtain ⟨M3, hM3_1, hM3⟩ := hstep 3 (by omega) (by omega)
  obtain ⟨M4, hM4_1, hM4⟩ := hstep 4 (by omega) (by omega)
  obtain ⟨M5, hM5_1, hM5⟩ := hstep 5 (by omega) (by omega)
  obtain ⟨M6, hM6_1, hM6⟩ := hstep 6 (by omega) (by omega)
  let M_pass : ℝ := max (max (max M1 M2) (max M3 M4)) (max M5 M6)
  have hMp_1 : 1 ≤ M_pass :=
    le_trans hM1_1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨M_pass, hMp_1, fun j hj1 hj6 t ht₁ ht₂ => ?_⟩
  have hτ_nn : 0 ≤ (-t) ^ (min 0 ((3 : ℝ) / 2 - (j : ℝ) - (2 * b - 2)) - 2 * δ) :=
    Real.rpow_nonneg (by linarith) _
  interval_cases j
  · exact le_trans (hM1 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hτ_nn)
  · exact le_trans (hM2 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hτ_nn)
  · exact le_trans (hM3 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hτ_nn)
  · exact le_trans (hM4 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hτ_nn)
  · exact le_trans (hM5 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hτ_nn)
  · exact le_trans (hM6 t ht₁ ht₂) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) hτ_nn)

/-- **Rank-6 Scaled Commuted Energy Bounds (`0 ≤ j ≤ 6`)**:
Under the Stage-I `δ = 1 / 10000` energy and logarithmic deformation bounds with `140 * Λ ≤ K_amp`,
there exists `M_init ≥ 1` such that for every `r ≤ 6` and all `t ∈ [-R, 0)`,
`sliceCurvEnergy4 g4 r t ≤ M_init * (-t) ^ (- (r : ℝ) - (1 : ℝ) / 100)`. -/
theorem rank6_scaled_energy_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ ε_low K_amp C_sol : ℝ}
    (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    (hε0 : 0 < ε_low) (hε_le_δ : ε_low ≤ (1 : ℝ) / 10000)
    (hK_amp : 140 * Λ ≤ K_amp) (hC_sol : 1 ≤ C_sol)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hexp : ∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
      Real.exp (K_amp * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
        C_sol * (R / (-t₂)) ^ ((1 : ℝ) / 10000))
    (hmom : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
        C_sol + ε_low ^ 2 * Real.log (R / r))
    (hw0_st1 : ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) 0 t ≤
        C_sol * (R / (-t)) ^ ((1 : ℝ) / 10000))
    (hw1_st1 : ∀ t : ℝ, -R ≤ t → t < 0 →
      sliceCurvEnergy4 (dev.pullbackMetric Φ) 1 t ≤
        C_sol * (-t)⁻¹ * (R / (-t)) ^ (2 * ((1 : ℝ) / 10000))) :
    ∃ M_init : ℝ, 1 ≤ M_init ∧
      ∀ r ≤ 6, ∀ t : ℝ, -R ≤ t → t < 0 →
        sliceCurvEnergy4 (dev.pullbackMetric Φ) r t ≤
          M_init * (-t) ^ (- (r : ℝ) - (1 : ℝ) / 100) := by
  let g4 := dev.pullbackMetric Φ
  let δ : ℝ := (1 : ℝ) / 10000
  have hδ0 : 0 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ ≤ 1 := by dsimp [δ]; norm_num
  -- Sharp `w_1` bound `w_1(s) ≤ C_w1 * (-s) ^ (-1 - 2 * δ)` from `hw1_st1`.
  let C_w1 : ℝ := max 1 (C_sol * R ^ (2 * δ))
  have hCw1_1 : 1 ≤ C_w1 := le_max_left _ _
  have hw1_sharp : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 1 s ≤ C_w1 * (-s) ^ (- (1 : ℝ) - 2 * δ) := by
    intro s hs₁ hs₂
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have h1 := hw1_st1 s hs₁ hs₂
    have hrw : C_sol * (-s)⁻¹ * (R / (-s)) ^ (2 * δ) =
        (C_sol * R ^ (2 * δ)) * (-s) ^ (- (1 : ℝ) - 2 * δ) := by
      rw [Real.div_rpow hR.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le,
          ← Real.rpow_neg_one (-s)]
      have hmul : (-s) ^ (-1 : ℝ) * (-s) ^ (-(2 * δ)) = (-s) ^ (- (1 : ℝ) - 2 * δ) := by
        rw [← Real.rpow_add hs_pos, ← sub_eq_add_neg]
      calc C_sol * (-s) ^ (-1 : ℝ) * (R ^ (2 * δ) * (-s) ^ (-(2 * δ)))
          = (C_sol * R ^ (2 * δ)) * ((-s) ^ (-1 : ℝ) * (-s) ^ (-(2 * δ))) := by ring
        _ = _ := by rw [hmul]
    change sliceCurvEnergy4 g4 1 s ≤ C_sol * (-s)⁻¹ * (R / (-s)) ^ (2 * δ) at h1
    rw [hrw] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _))
  -- Base `r = 0` and `r = 1` with exponent `-r - 1 / 100`.
  let M0 : ℝ := max 1 (C_sol * R ^ δ * R ^ ((-δ) - (- ((0 : ℕ) : ℝ) - (1 : ℝ) / 100)))
  have hw0_b : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 0 s ≤ M0 * (-s) ^ (- ((0 : ℕ) : ℝ) - (1 : ℝ) / 100) := by
    intro s hs₁ hs₂
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have hs_le : -s ≤ R := by linarith
    have h1 := hw0_st1 s hs₁ hs₂
    change sliceCurvEnergy4 g4 0 s ≤ C_sol * (R / (-s)) ^ δ at h1
    rw [Real.div_rpow hR.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, ← mul_assoc] at h1
    have hsh := rpow_le_rpow_of_le_radius hs_pos hs_le
      (show - ((0 : ℕ) : ℝ) - (1 : ℝ) / 100 ≤ -δ by dsimp [δ]; norm_num)
    have hm := le_trans h1 (mul_le_mul_of_nonneg_left hsh (by positivity))
    rw [← mul_assoc] at hm
    exact le_trans hm (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _))
  let M1 : ℝ := max M0 (C_w1 * R ^ ((- (1 : ℝ) - 2 * δ) - (- ((1 : ℕ) : ℝ) - (1 : ℝ) / 100)))
  have hM1_1 : 1 ≤ M1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw_le1 : ∀ r < 2, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M1 * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have hs_le : -s ≤ R := by linarith
    interval_cases r
    · exact le_trans (hw0_b s hs₁ hs₂)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _))
    · have h1 := hw1_sharp s hs₁ hs₂
      have hsh := rpow_le_rpow_of_le_radius hs_pos hs_le
        (show - ((1 : ℕ) : ℝ) - (1 : ℝ) / 100 ≤ - (1 : ℝ) - 2 * δ by dsimp [δ]; norm_num)
      have hm := le_trans h1 (mul_le_mul_of_nonneg_left hsh (by linarith))
      rw [← mul_assoc] at hm
      exact le_trans hm (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _))
  -- Critical ranks `j = 2` and `j = 3`.
  obtain ⟨M2_raw, hM2_1, hM2_raw⟩ := rank_energy_step_critical dev hR hΛ hε0 hε_le_δ
    hK_amp hC_sol W hexp hmom (Or.inl rfl) hM1_1 hCw1_1 hw_le1 hw1_sharp
  let M2 : ℝ := max M1 M2_raw
  have hM2_ge1 : 1 ≤ M2 := le_trans hM1_1 (le_max_left _ _)
  have hw_le2 : ∀ r < 3, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M2 * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have hs_nn := Real.rpow_nonneg (neg_pos.mpr hs₂).le (- (r : ℝ) - (1 : ℝ) / 100)
    by_cases hlt : r < 2
    · exact le_trans (hw_le1 r hlt s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
    · obtain rfl : r = 2 := by omega
      exact le_trans (hM2_raw s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
  obtain ⟨M3_raw, _, hM3_raw⟩ := rank_energy_step_critical dev hR hΛ hε0 hε_le_δ
    hK_amp hC_sol W hexp hmom (Or.inr rfl) hM2_ge1 hCw1_1 hw_le2 hw1_sharp
  let M3 : ℝ := max M2 M3_raw
  have hM3_ge1 : 1 ≤ M3 := le_trans hM2_ge1 (le_max_left _ _)
  have hw_le3 : ∀ r ≤ 3, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M3 * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have hs_nn := Real.rpow_nonneg (neg_pos.mpr hs₂).le (- (r : ℝ) - (1 : ℝ) / 100)
    by_cases hlt : r < 3
    · exact le_trans (hw_le2 r hlt s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
    · obtain rfl : r = 3 := by omega
      exact le_trans (hM3_raw s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
  -- Subcritical ranks `j = 4, 5, 6` via `rank_energy_step_subcritical` + `rpow_le_rpow_of_le_radius`.
  have hsub_upgrade : ∀ {N : ℕ} (hN3 : 3 ≤ N) (hN5 : N ≤ 5) {M_prev : ℝ} (hMp : 1 ≤ M_prev),
      (∀ r ≤ N, ∀ s : ℝ, -R ≤ s → s < 0 →
        sliceCurvEnergy4 g4 r s ≤ M_prev * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100)) →
      ∃ M_next : ℝ, 1 ≤ M_next ∧
        ∀ r ≤ N + 1, ∀ s : ℝ, -R ≤ s → s < 0 →
          sliceCurvEnergy4 g4 r s ≤ M_next * (-s) ^ (- (r : ℝ) - (1 : ℝ) / 100) := by
    intro N hN3 hN5 M_prev hMp hwN
    have hj_le6 : N + 1 ≤ 6 := by omega
    have hcov : ∀ i < N + 1, min i (N + 1 - 1 - i) + 2 ≤ N ∧ max i (N + 1 - 1 - i) ≤ N := by
      intro i hi
      have hsum : min i (N - i) + max i (N - i) = N := by rw [min_add_max]; omega
      have hle : min i (N - i) ≤ max i (N - i) := min_le_max
      have h1 : N + 1 - 1 - i = N - i := rfl
      rw [h1]; omega
    have hgap : (1 : ℝ) / 100 ≤ |(1 : ℝ) / 2 - ((N + 1 : ℕ) : ℝ) - 2 * ((1 : ℝ) / 100)| := by
      have hN_r : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
      have hnp : (1 : ℝ) / 2 - ((N + 1 : ℕ) : ℝ) - 2 * ((1 : ℝ) / 100) ≤ 0 := by
        push_cast; linarith
      rw [abs_of_nonpos hnp]; push_cast; linarith
    obtain ⟨Mj_raw, hMj1, hMj_raw⟩ := rank_energy_step_subcritical dev hR hΛ hδ0 hδ1 hε0 hε_le_δ
      hK_amp hC_sol W hexp hmom hj_le6 hcov hMp hgap hwN
    let γ_j : ℝ := min 0 ((1 : ℝ) / 2 - ((N + 1 : ℕ) : ℝ) - 2 * ((1 : ℝ) / 100)) - 2 * δ
    have hexp_impr : - ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / 100 ≤ γ_j := by
      have hN_r : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
      have hnp : (1 : ℝ) / 2 - ((N + 1 : ℕ) : ℝ) - 2 * ((1 : ℝ) / 100) ≤ 0 := by
        push_cast; linarith
      dsimp [γ_j, δ]; rw [min_eq_right hnp]; push_cast; linarith
    let M_next : ℝ := max M_prev
      (Mj_raw * R ^ (γ_j - (- ((N + 1 : ℕ) : ℝ) - (1 : ℝ) / 100)))
    refine ⟨M_next, le_trans hMp (le_max_left _ _), fun r hr s hs₁ hs₂ => ?_⟩
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have hs_le : -s ≤ R := by linarith
    have hs_nn := Real.rpow_nonneg hs_pos.le (- (r : ℝ) - (1 : ℝ) / 100)
    by_cases hle : r ≤ N
    · exact le_trans (hwN r hle s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
    · obtain rfl : r = N + 1 := by omega
      have h1 := hMj_raw s hs₁ hs₂
      have hsh := rpow_le_rpow_of_le_radius hs_pos hs_le hexp_impr
      have hm := le_trans h1 (mul_le_mul_of_nonneg_left hsh (by linarith))
      rw [← mul_assoc] at hm
      exact le_trans hm (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
  obtain ⟨M4, hM4_1, hw_le4⟩ := hsub_upgrade (by omega : 3 ≤ 3) (by omega : 3 ≤ 5) hM3_ge1 hw_le3
  obtain ⟨M5, hM5_1, hw_le5⟩ := hsub_upgrade (by omega : 3 ≤ 4) (by omega : 4 ≤ 5) hM4_1 hw_le4
  obtain ⟨M6, hM6_1, hw_le6⟩ := hsub_upgrade (by omega : 3 ≤ 5) (by omega : 5 ≤ 5) hM5_1 hw_le5
  exact ⟨M6, hM6_1, hw_le6⟩

/-- **Stage-IIa Pointwise Curvature Bootstrap Theorem (`exists_eps_pointwise_curv_bootstrap`)**:
For every `Λ ≥ 2` and every extra amplification requirement `K_extra ≥ 1`, there exists
`ε_boot > 0` depending **only** on `(Λ, K_extra)` (`ε_boot ≤ 1 / 10000`, `ε_boot ≤ 1 / K_extra`)
such that for any 4D vacuum development `(M, dev)`, any `R > 0`, and any admissible shrinking-cone
window `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` satisfying `HasSmallLogDeformationAvg4 dev R Φ ε_boot`,
there exists a solution constant `C_boot ≥ 1` such that:
1. `exp(K_extra * ∫_{t₁}^{t₂} H(s) ds) ≤ C_boot * (R / (-t₂)) ^ (1 / 10000)` on `[-R, 0)`;
2. `∫_r^R v H(-v)² dv ≤ C_boot + ε_boot² log(R / r)` for all `r ∈ (0, R]`;
3. for every `r₁ ∈ (0, R]`, there exists a late anchor slice `a ∈ (0, r₁)` with `a * H(-a) ≤ ε_boot`;
4. **Equation (6)** (`C²` integrable pointwise curvature control across `t ↑ 0`):
   `u_0(t) + u_1(t) + u_2(t) ≤ C_boot * (-t) ^ (-16 / 100)` for all `t ∈ [-R, 0)`. -/
theorem exists_eps_pointwise_curv_bootstrap
    {Λ K_extra : ℝ} (hΛ : (2 : ℝ) ≤ Λ) (hK : (1 : ℝ) ≤ K_extra) :
    ∃ ε_boot : ℝ, 0 < ε_boot ∧ ε_boot ≤ (1 : ℝ) / 10000 ∧ ε_boot ≤ 1 / K_extra ∧
      ∀ {M : Type*} [TopologicalSpace M]
        (dev : VacuumDevelopment4 M) {R : ℝ} (_hR : 0 < R)
        {Φ : SpacetimePt4 → M} (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
        HasSmallLogDeformationAvg4 dev R Φ ε_boot →
        let g4 := dev.pullbackMetric Φ
        ∃ C_boot : ℝ, 1 ≤ C_boot ∧
          (∀ t₁ t₂ : ℝ, -R ≤ t₁ → t₁ ≤ t₂ → t₂ < 0 →
            Real.exp (K_extra * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) ≤
              C_boot * (R / (-t₂)) ^ ((1 : ℝ) / 10000)) ∧
          (∀ r : ℝ, 0 < r → r ≤ R →
            (∫ v in r..R, v * (windowDeformationMax4 dev Φ (-v)) ^ 2) ≤
              C_boot + ε_boot ^ 2 * Real.log (R / r)) ∧
          (∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ R →
            ∃ a : ℝ, 0 < a ∧ a < r₁ ∧ a * windowDeformationMax4 dev Φ (-a) ≤ ε_boot) ∧
          (∀ t : ℝ, -R ≤ t → t < 0 →
            sliceCurvMax4 g4 0 t + sliceCurvMax4 g4 1 t + sliceCurvMax4 g4 2 t ≤
              C_boot * (-t) ^ (-(16 : ℝ) / 100)) := by
  let δ : ℝ := (1 : ℝ) / 10000
  have hδ0 : 0 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ ≤ 1 := by dsimp [δ]; norm_num
  let K_amp : ℝ := max K_extra (140 * Λ)
  have hKamp_pos : 0 < K_amp := lt_of_lt_of_le zero_lt_one (le_trans hK (le_max_left _ _))
  have hKextra_le : K_extra ≤ K_amp := le_max_left _ _
  have h140_le : 140 * Λ ≤ K_amp := le_max_right _ _
  obtain ⟨ε_boot, hε_pos, hε_le_δ, hε_le_invKamp, hst1⟩ :=
    exists_eps_low_order_commuted_energy_bounds hΛ hδ0 hδ1 hKamp_pos
  have hε_le_invK : ε_boot ≤ 1 / K_extra :=
    le_trans hε_le_invKamp (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hK) hKextra_le)
  refine ⟨ε_boot, hε_pos, hε_le_δ, hε_le_invK, ?_⟩
  intro M _ dev R hR Φ W hsmall g4
  obtain ⟨C_sol, hC_sol, hexp_amp, hmom, _, hw0_st1, hw1_st1, hanchor⟩ :=
    hst1 dev hR W hsmall
  -- Step 0: Rank-6 scaled energies `w_r(t) ≤ M_init * (-t) ^ (3/2 - r - 1.51)` for `0 ≤ r ≤ 6`.
  obtain ⟨M_init, hMinit_1, hw_init_raw⟩ := rank6_scaled_energy_bounds dev hR hΛ hε_pos hε_le_δ
    h140_le hC_sol W hexp_amp hmom hw0_st1 hw1_st1
  have hw_b0 : ∀ r ≤ 6, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M_init * (-s) ^ ((3 : ℝ) / 2 - (r : ℝ) - (151 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have h := hw_init_raw r hr s hs₁ hs₂
    have hexp_eq : - (r : ℝ) - (1 : ℝ) / 100 = (3 : ℝ) / 2 - (r : ℝ) - (151 : ℝ) / 100 := by ring
    rwa [hexp_eq] at h
  -- Pass 1 (`b = 1.51`, `c = 1.02`, `k = 1`, closing `b' = 1.03`).
  have hgap1 : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      (1 : ℝ) / 100 ≤ |(3 : ℝ) / 2 - (j : ℝ) - (2 * ((151 : ℝ) / 100) - 2)| := by
    intro j hj1 hj6; interval_cases j <;> norm_num
  obtain ⟨Mp1, hMp1_1, hwp1⟩ := bootstrap_energy_pass_le dev hR hΛ hδ0 hδ1 hε_pos hε_le_δ
    h140_le hC_sol W hexp_amp hmom hMinit_1 hgap1 hw_b0
  have hu1_p1 : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvMax4 g4 1 s ≤
        (12 * sobolevCurvConst4 Λ 1 * Mp1) *
          (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
          (-s) ^ (-(202 : ℝ) / 100 - 2 * δ) := by
    intro s hs₁ hs₂
    let θ1 : ℝ := (102 : ℝ) / 100 + 2 * δ - (3 : ℝ) / 2
    have h_r : ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
        sliceCurvEnergy4 g4 r s ≤ Mp1 * (-s) ^ (- (r : ℝ) - θ1) := by
      intro r hr1 hr3
      have h := hwp1 r hr1 (by omega) s hs₁ hs₂
      have hexp_eq : min 0 ((3 : ℝ) / 2 - (r : ℝ) - (2 * ((151 : ℝ) / 100) - 2)) - 2 * δ =
          - (r : ℝ) - θ1 := by
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hnp : (3 : ℝ) / 2 - (r : ℝ) - (2 * ((151 : ℝ) / 100) - 2) ≤ 0 := by linarith
        rw [min_eq_right hnp]; dsimp [θ1]; ring
      rwa [hexp_eq] at h
    have hu := sobolev_curvMax_from_scaled_energies dev hΛ W (by linarith : 0 ≤ Mp1) ⟨hs₁, hs₂⟩
      (h_r 1 le_rfl (by omega)) (h_r 2 (by omega) (by omega)) (h_r 3 (by omega) le_rfl)
    have hexp_u : - ((1 : ℕ) : ℝ) - (3 : ℝ) / 2 - θ1 = -(202 : ℝ) / 100 - 2 * δ := by
      dsimp [θ1]; push_cast; ring
    rwa [hexp_u] at hu
  obtain ⟨Mu0_1, hMu0_1_ge1, hMu0_1⟩ := sliceCurvMax4_descent_weighted_le dev hR hΛ hδ0 hδ1
    hε_pos hε_le_δ h140_le hC_sol W hexp_amp hmom (by omega : (0 : ℕ) ≤ 3)
    (mul_nonneg (mul_nonneg (by norm_num) (sobolevCurvConst4_pos hΛ 1).le) (by linarith))
    (by dsimp [δ]; norm_num : (-(202 : ℝ) / 100 - 2 * δ) + 1 ≤ -(1 : ℝ) / 100) hu1_p1
  obtain ⟨Mw0_1, hMw0_1_ge1, hMw0_1⟩ := sliceCurvEnergy4_from_curvMax_rpow_le dev hR hΛ W
    (by linarith : 0 ≤ Mu0_1)
    (by dsimp [δ]; norm_num : (3 : ℝ) / 2 - ((0 : ℕ) : ℝ) - (103 : ℝ) / 100 ≤
      (3 : ℝ) / 2 + ((-(202 : ℝ) / 100 - 2 * δ) + 1 - 2 * δ)) hMu0_1
  let R_max1 : ℝ := max (R ^ ((1 : ℝ) / 100 - 2 * δ)) 1
  let M_b1 : ℝ := max Mw0_1 (Mp1 * R_max1)
  have hMb1_1 : 1 ≤ M_b1 := le_trans hMw0_1_ge1 (le_max_left _ _)
  have hw_b1 : ∀ r ≤ 6, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M_b1 * (-s) ^ ((3 : ℝ) / 2 - (r : ℝ) - (103 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have hs_le : -s ≤ R := by linarith
    have hs_nn := Real.rpow_nonneg hs_pos.le ((3 : ℝ) / 2 - (r : ℝ) - (103 : ℝ) / 100)
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact le_trans (hMw0_1 s hs₁ hs₂) (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
    · have h1 := hwp1 r hr_pos hr s hs₁ hs₂
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have hnp : (3 : ℝ) / 2 - (r : ℝ) - (2 * ((151 : ℝ) / 100) - 2) ≤ 0 := by linarith
      rw [min_eq_right hnp] at h1
      have hsh := rpow_le_rpow_of_le_radius hs_pos hs_le
        (show (3 : ℝ) / 2 - (r : ℝ) - (103 : ℝ) / 100 ≤
          (3 : ℝ) / 2 - (r : ℝ) - (2 * ((151 : ℝ) / 100) - 2) - 2 * δ by dsimp [δ]; linarith)
      have hsub_eq : ((3 : ℝ) / 2 - (r : ℝ) - (2 * ((151 : ℝ) / 100) - 2) - 2 * δ) -
          ((3 : ℝ) / 2 - (r : ℝ) - (103 : ℝ) / 100) = (1 : ℝ) / 100 - 2 * δ := by ring
      rw [hsub_eq] at hsh
      have hm := le_trans h1 (mul_le_mul_of_nonneg_left hsh (by linarith))
      rw [← mul_assoc] at hm
      have hR_le : Mp1 * R ^ ((1 : ℝ) / 100 - 2 * δ) ≤ M_b1 :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (le_max_right _ _)
      exact le_trans hm (mul_le_mul_of_nonneg_right hR_le hs_nn)
  -- Pass 2 (`b = 1.03`, `c = 0.06`, `k = 2`, closing `b'' = 0.07`).
  have hgap2 : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      (1 : ℝ) / 100 ≤ |(3 : ℝ) / 2 - (j : ℝ) - (2 * ((103 : ℝ) / 100) - 2)| := by
    intro j hj1 hj6; interval_cases j <;> norm_num
  obtain ⟨Mp2, hMp2_1, hwp2⟩ := bootstrap_energy_pass_le dev hR hΛ hδ0 hδ1 hε_pos hε_le_δ
    h140_le hC_sol W hexp_amp hmom hMb1_1 hgap2 hw_b1
  have hu2_p2 : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvMax4 g4 2 s ≤
        (12 * sobolevCurvConst4 Λ 2 * Mp2) *
          (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
          (-s) ^ (-(206 : ℝ) / 100 - 2 * δ) := by
    intro s hs₁ hs₂
    let θ2 : ℝ := (6 : ℝ) / 100 + 2 * δ - (3 : ℝ) / 2
    have h_r : ∀ r : ℕ, 2 ≤ r → r ≤ 4 →
        sliceCurvEnergy4 g4 r s ≤ Mp2 * (-s) ^ (- (r : ℝ) - θ2) := by
      intro r hr2 hr4
      have h := hwp2 r (by omega) (by omega) s hs₁ hs₂
      have hexp_eq : min 0 ((3 : ℝ) / 2 - (r : ℝ) - (2 * ((103 : ℝ) / 100) - 2)) - 2 * δ =
          - (r : ℝ) - θ2 := by
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hnp : (3 : ℝ) / 2 - (r : ℝ) - (2 * ((103 : ℝ) / 100) - 2) ≤ 0 := by linarith
        rw [min_eq_right hnp]; dsimp [θ2]; ring
      rwa [hexp_eq] at h
    have hu := sobolev_curvMax_from_scaled_energies dev hΛ W (by linarith : 0 ≤ Mp2) ⟨hs₁, hs₂⟩
      (h_r 2 le_rfl (by omega)) (h_r 3 (by omega) (by omega)) (h_r 4 (by omega) le_rfl)
    have hexp_u : - ((2 : ℕ) : ℝ) - (3 : ℝ) / 2 - θ2 = -(206 : ℝ) / 100 - 2 * δ := by
      dsimp [θ2]; ring
    rwa [hexp_u] at hu
  obtain ⟨Mu1_2, hMu1_2_ge1, hMu1_2⟩ := sliceCurvMax4_descent_weighted_le dev hR hΛ hδ0 hδ1
    hε_pos hε_le_δ h140_le hC_sol W hexp_amp hmom (by omega : (1 : ℕ) ≤ 3)
    (mul_nonneg (mul_nonneg (by norm_num) (sobolevCurvConst4_pos hΛ 2).le) (by linarith))
    (by dsimp [δ]; norm_num : (-(206 : ℝ) / 100 - 2 * δ) + 1 ≤ -(1 : ℝ) / 100) hu2_p2
  obtain ⟨Mu0_2, hMu0_2_ge1, hMu0_2⟩ := sliceCurvMax4_descent_rpow_le dev hR hΛ hδ0
    h140_le hC_sol W hexp_amp (by omega : (0 : ℕ) ≤ 3) (by linarith : 0 ≤ Mu1_2)
    (by dsimp [δ]; norm_num : (1 : ℝ) / 100 ≤ |((-(206 : ℝ) / 100 - 2 * δ) + 1 - 2 * δ) + 1|)
    hMu1_2
  obtain ⟨Mw0_2, hMw0_2_ge1, hMw0_2⟩ := sliceCurvEnergy4_from_curvMax_rpow_le dev hR hΛ W
    (by linarith : 0 ≤ Mu0_2)
    (by dsimp [δ]; norm_num : (3 : ℝ) / 2 - ((0 : ℕ) : ℝ) - (7 : ℝ) / 100 ≤
      (3 : ℝ) / 2 + (min 0 (((-(206 : ℝ) / 100 - 2 * δ) + 1 - 2 * δ) + 1) - δ)) hMu0_2
  obtain ⟨Mw1_2, hMw1_2_ge1, hMw1_2⟩ := sliceCurvEnergy4_from_curvMax_rpow_le dev hR hΛ W
    (by linarith : 0 ≤ Mu1_2)
    (by dsimp [δ]; norm_num : (3 : ℝ) / 2 - ((1 : ℕ) : ℝ) - (7 : ℝ) / 100 ≤
      (3 : ℝ) / 2 + ((-(206 : ℝ) / 100 - 2 * δ) + 1 - 2 * δ)) hMu1_2
  let M_b2 : ℝ := max (max Mw0_2 Mw1_2) (Mp2 * R_max1)
  have hMb2_1 : 1 ≤ M_b2 := le_trans hMw0_2_ge1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hw_b2 : ∀ r ≤ 6, ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvEnergy4 g4 r s ≤ M_b2 * (-s) ^ ((3 : ℝ) / 2 - (r : ℝ) - (7 : ℝ) / 100) := by
    intro r hr s hs₁ hs₂
    have hs_pos : 0 < -s := neg_pos.mpr hs₂
    have hs_le : -s ≤ R := by linarith
    have hs_nn := Real.rpow_nonneg hs_pos.le ((3 : ℝ) / 2 - (r : ℝ) - (7 : ℝ) / 100)
    by_cases hr01 : r < 2
    · interval_cases r
      · exact le_trans (hMw0_2 s hs₁ hs₂)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hs_nn)
      · exact le_trans (hMw1_2 s hs₁ hs₂)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hs_nn)
    · have hr2 : 2 ≤ r := by omega
      have h1 := hwp2 r (by omega) hr s hs₁ hs₂
      have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hnp : (3 : ℝ) / 2 - (r : ℝ) - (2 * ((103 : ℝ) / 100) - 2) ≤ 0 := by linarith
      rw [min_eq_right hnp] at h1
      have hsh := rpow_le_rpow_of_le_radius hs_pos hs_le
        (show (3 : ℝ) / 2 - (r : ℝ) - (7 : ℝ) / 100 ≤
          (3 : ℝ) / 2 - (r : ℝ) - (2 * ((103 : ℝ) / 100) - 2) - 2 * δ by dsimp [δ]; linarith)
      have hsub_eq : ((3 : ℝ) / 2 - (r : ℝ) - (2 * ((103 : ℝ) / 100) - 2) - 2 * δ) -
          ((3 : ℝ) / 2 - (r : ℝ) - (7 : ℝ) / 100) = (1 : ℝ) / 100 - 2 * δ := by ring
      rw [hsub_eq] at hsh
      have hm := le_trans h1 (mul_le_mul_of_nonneg_left hsh (by linarith))
      rw [← mul_assoc] at hm
      have hR_le : Mp2 * R ^ ((1 : ℝ) / 100 - 2 * δ) ≤ M_b2 :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (le_max_right _ _)
      exact le_trans hm (mul_le_mul_of_nonneg_right hR_le hs_nn)
  -- Pass 3 (`b = 0.07`, `c = -1.86`, `k = 4`, descending `u_4 → u_3 → u_2 → u_1 → u_0` to Eq. (6)).
  have hgap3 : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      (1 : ℝ) / 100 ≤ |(3 : ℝ) / 2 - (j : ℝ) - (2 * ((7 : ℝ) / 100) - 2)| := by
    intro j hj1 hj6; interval_cases j <;> norm_num
  obtain ⟨Mp3, hMp3_1, hwp3⟩ := bootstrap_energy_pass_le dev hR hΛ hδ0 hδ1 hε_pos hε_le_δ
    h140_le hC_sol W hexp_amp hmom hMb2_1 hgap3 hw_b2
  have hu4_p3 : ∀ s : ℝ, -R ≤ s → s < 0 →
      sliceCurvMax4 g4 4 s ≤
        (12 * sobolevCurvConst4 Λ 4 * Mp3) *
          (1 + (-s) ^ 2 * (windowDeformationMax4 dev Φ s) ^ 2) *
          (-s) ^ (-(214 : ℝ) / 100 - 2 * δ) := by
    intro s hs₁ hs₂
    let θ3 : ℝ := -(186 : ℝ) / 100 + 2 * δ - (3 : ℝ) / 2
    have h_r : ∀ r : ℕ, 4 ≤ r → r ≤ 6 →
        sliceCurvEnergy4 g4 r s ≤ Mp3 * (-s) ^ (- (r : ℝ) - θ3) := by
      intro r hr4 hr6
      have h := hwp3 r (by omega) hr6 s hs₁ hs₂
      have hexp_eq : min 0 ((3 : ℝ) / 2 - (r : ℝ) - (2 * ((7 : ℝ) / 100) - 2)) - 2 * δ =
          - (r : ℝ) - θ3 := by
        have hr_ge4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        have hnp : (3 : ℝ) / 2 - (r : ℝ) - (2 * ((7 : ℝ) / 100) - 2) ≤ 0 := by linarith
        rw [min_eq_right hnp]; dsimp [θ3]; ring
      rwa [hexp_eq] at h
    have hu := sobolev_curvMax_from_scaled_energies dev hΛ W (by linarith : 0 ≤ Mp3) ⟨hs₁, hs₂⟩
      (h_r 4 le_rfl (by omega)) (h_r 5 (by omega) (by omega)) (h_r 6 (by omega) le_rfl)
    have hexp_u : - ((4 : ℕ) : ℝ) - (3 : ℝ) / 2 - θ3 = -(214 : ℝ) / 100 - 2 * δ := by
      dsimp [θ3]; ring
    rwa [hexp_u] at hu
  obtain ⟨Mu3, hMu3_1, hMu3⟩ := sliceCurvMax4_descent_weighted_le dev hR hΛ hδ0 hδ1
    hε_pos hε_le_δ h140_le hC_sol W hexp_amp hmom (by omega : (3 : ℕ) ≤ 3)
    (mul_nonneg (mul_nonneg (by norm_num) (sobolevCurvConst4_pos hΛ 4).le) (by linarith))
    (by dsimp [δ]; norm_num : (-(214 : ℝ) / 100 - 2 * δ) + 1 ≤ -(1 : ℝ) / 100) hu4_p3
  let α3 : ℝ := (-(214 : ℝ) / 100 - 2 * δ) + 1 - 2 * δ
  obtain ⟨Mu2, hMu2_1, hMu2⟩ := sliceCurvMax4_descent_rpow_le dev hR hΛ hδ0
    h140_le hC_sol W hexp_amp (by omega : (2 : ℕ) ≤ 3) (by linarith : 0 ≤ Mu3)
    (by dsimp [α3, δ]; norm_num : (1 : ℝ) / 100 ≤ |α3 + 1|) hMu3
  let α2 : ℝ := min 0 (α3 + 1) - δ
  obtain ⟨Mu1, hMu1_1, hMu1⟩ := sliceCurvMax4_descent_rpow_le dev hR hΛ hδ0
    h140_le hC_sol W hexp_amp (by omega : (1 : ℕ) ≤ 3) (by linarith : 0 ≤ Mu2)
    (by dsimp [α2, α3, δ]; norm_num : (1 : ℝ) / 100 ≤ |α2 + 1|) hMu2
  let α1 : ℝ := min 0 (α2 + 1) - δ
  obtain ⟨Mu0, hMu0_1, hMu0⟩ := sliceCurvMax4_descent_rpow_le dev hR hΛ hδ0
    h140_le hC_sol W hexp_amp (by omega : (0 : ℕ) ≤ 3) (by linarith : 0 ≤ Mu1)
    (by dsimp [α1, α2, α3, δ]; norm_num : (1 : ℝ) / 100 ≤ |α1 + 1|) hMu1
  let α0 : ℝ := min 0 (α1 + 1) - δ
  -- Consolidate `u_0 + u_1 + u_2 ≤ C_boot * (-t) ^ (-16 / 100)` and Stage-I bounds.
  let C_u_sum : ℝ :=
    Mu0 * R ^ (α0 - (-(16 : ℝ) / 100)) +
    Mu1 * R ^ (α1 - (-(16 : ℝ) / 100)) +
    Mu2 * R ^ (α2 - (-(16 : ℝ) / 100))
  let C_boot : ℝ := max C_sol C_u_sum
  have hCboot_1 : 1 ≤ C_boot := le_trans hC_sol (le_max_left _ _)
  refine ⟨C_boot, hCboot_1, ?_, ?_, hanchor, ?_⟩
  · intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hτ_pos : 0 < -t₂ := neg_pos.mpr ht₂
    obtain ⟨_, hH_nn, _⟩ := continuousOn_windowDeformationMax4 dev W hτ_pos (by linarith)
    have hint_nn : 0 ≤ ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s :=
      intervalIntegral.integral_nonneg ht₁₂ fun s hs =>
        hH_nn s ⟨le_trans ht₁ hs.1, by simpa using hs.2⟩
    have h1 := le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKextra_le hint_nn))
      (hexp_amp t₁ t₂ ht₁ ht₁₂ ht₂)
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_nonneg hR.le hτ_pos.le) _))
  · intro r hr0 hrR
    have h1 := hmom r hr0 hrR
    have hle : C_sol ≤ C_boot := le_max_left _ _
    linarith
  · intro t ht₁ ht₂
    have hτ_pos : 0 < -t := neg_pos.mpr ht₂
    have hτ_le_R : -t ≤ R := by linarith
    have hb0 : sliceCurvMax4 g4 0 t ≤
        (Mu0 * R ^ (α0 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) := by
      have hsh := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R
        (by dsimp [α0, α1, α2, α3, δ]; norm_num : -(16 : ℝ) / 100 ≤ α0)
      have hm := le_trans (hMu0 t ht₁ ht₂) (mul_le_mul_of_nonneg_left hsh (by linarith))
      rwa [← mul_assoc] at hm
    have hb1 : sliceCurvMax4 g4 1 t ≤
        (Mu1 * R ^ (α1 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) := by
      have hsh := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R
        (by dsimp [α1, α2, α3, δ]; norm_num : -(16 : ℝ) / 100 ≤ α1)
      have hm := le_trans (hMu1 t ht₁ ht₂) (mul_le_mul_of_nonneg_left hsh (by linarith))
      rwa [← mul_assoc] at hm
    have hb2 : sliceCurvMax4 g4 2 t ≤
        (Mu2 * R ^ (α2 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) := by
      have hsh := rpow_le_rpow_of_le_radius hτ_pos hτ_le_R
        (by dsimp [α2, α3, δ]; norm_num : -(16 : ℝ) / 100 ≤ α2)
      have hm := le_trans (hMu2 t ht₁ ht₂) (mul_le_mul_of_nonneg_left hsh (by linarith))
      rwa [← mul_assoc] at hm
    have hsum := add_le_add (add_le_add hb0 hb1) hb2
    have hrw : (Mu0 * R ^ (α0 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) +
          (Mu1 * R ^ (α1 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) +
          (Mu2 * R ^ (α2 - (-(16 : ℝ) / 100))) * (-t) ^ (-(16 : ℝ) / 100) =
        C_u_sum * (-t) ^ (-(16 : ℝ) / 100) := by dsimp [C_u_sum]; ring
    rw [hrw] at hsum
    exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))


end TruthMines.VacuumShrinkingEndContinuation
end
