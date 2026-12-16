import TruthMines.SelfSimilarVacuumTwist.AzimuthalPullback

/-!
# Linearized `v`-Shift Double-Null Seed Model and Finite-`ε` Azimuthal Pullback `C²(W₁)` Bridge

This module constructs the smooth global Cartesian linearized `v`-shift double-null seed metric
`fgVDNLinearWave = fgAxialQuadrupoleWave + L_{X_vDN} η` corresponding to incoming Fefferman–Graham
quadrupole data at `{v = 0}` (`IncomingNullCone`), verifies its exact `v`-shift double-null gauge
identities (`g_vDN^lin(L_-, ·) = 0`, `g_vDN^lin(L_+, L_+) = 0`, `g_vDN^lin|_{t = -r} = 0`), proves
exact finite-`ε` invariance of `g(K, K)` under `azimuthalShiftMap (-ε)`, and establishes the
quantitative `C²(UnitRadiusDoubleConeSlice)` pullback approximation `azimuthalPullback_c2_approx`
together with `biConeVDNLinearFiniteEpsObstruction`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Global Cartesian `v`-Shift Double-Null Linearized Seed `fgVDNLinearWave` -/

/-- Smooth `K`-homogeneous azimuthal shift generator vector field
`X_vDN(x) = Φ_vDN(x) · ∂_φ = ![0, -Φ_vDN(x) x₂, Φ_vDN(x) x₁, 0]` on `ℝ⁴ \ {r = 0}`. -/
noncomputable def fgVDNGaugeVec (x : Spacetime4) : Spacetime4 :=
  fgVShiftCartesianAngle x • azimuthalKillingVec x

/-- Smooth global Cartesian linearized `v`-shift double-null seed metric perturbation
`g_vDN^lin = g^(1)_FG + L_{X_vDN} η` on `ℝ⁴ \ {r = 0}`. -/
noncomputable def fgVDNLinearWave (x : Spacetime4) : MetricTensor4 :=
  fgAxialQuadrupoleWave x + lieDerivMetric fgVDNGaugeVec (fun _ => minkowskiMetric) x

/-- Incoming radial null generator `L_-(x) = ∂_t - (x_i / r) ∂_i` (`= (1 / r) ∂_u` up to positive
radial rescaling). -/
noncomputable def incomingNullGen (x : Spacetime4) : Spacetime4 :=
  ![1, -x 1 / spatialRadius x, -x 2 / spatialRadius x, -x 3 / spatialRadius x]

/-- Outgoing radial null generator `L_+(x) = ∂_t + (x_i / r) ∂_i` (`= ∂_v` up to positive
rescaling; on `OutgoingNullCone`, `K(x) = r · L_+(x)`). -/
noncomputable def outgoingNullGen (x : Spacetime4) : Spacetime4 :=
  ![1, x 1 / spatialRadius x, x 2 / spatialRadius x, x 3 / spatialRadius x]

theorem fgVDNLinearWave_isSymm (x : Spacetime4) :
    (fgVDNLinearWave x).IsSymm := by
  ext μ ν
  simp only [fgVDNLinearWave, Matrix.transpose_apply, Matrix.add_apply]
  have h1 : fgAxialQuadrupoleWave x ν μ = fgAxialQuadrupoleWave x μ ν :=
    congr_fun (congr_fun (fgAxialQuadrupoleWave_isSymm x) μ) ν
  have h2 : lieDerivMetric fgVDNGaugeVec (fun _ => minkowskiMetric) x ν μ =
      lieDerivMetric fgVDNGaugeVec (fun _ => minkowskiMetric) x μ ν := by
    simp only [lieDerivMetric, Matrix.of_apply, partialDeriv_const, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hm1 : minkowskiMetric α μ = minkowskiMetric μ α := minkowskiMetric_isSymm.apply μ α
    have hm2 : minkowskiMetric ν α = minkowskiMetric α ν := minkowskiMetric_isSymm.apply α ν
    rw [hm1, hm2]
    ring
  rw [h1, h2]

theorem partialDeriv_spatialRadiusSq_eq (μ : Fin 4) (x : Spacetime4) :
    partialDeriv spatialRadiusSq μ x = if μ = 0 then 0 else 2 * x μ := by
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt
  have hsq : ∀ i : Fin 4,
      partialDeriv (fun y : Spacetime4 => y i ^ 2) μ x =
        2 * x i * (if μ = i then 1 else 0) := by
    intro i
    have hrew : (fun y : Spacetime4 => y i ^ 2) = fun y => y i * y i := by
      funext y; ring
    rw [hrew, partialDeriv_mul (hc i) (hc i) μ, partialDeriv_coord]
    ring
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y i ^ 2) x :=
    fun i => (hc i).pow 2
  unfold spatialRadiusSq
  rw [partialDeriv_add ((hd 1).fun_add (hd 2)) (hd 3) μ,
    partialDeriv_add (hd 1) (hd 2) μ, hsq 1, hsq 2, hsq 3]
  fin_cases μ <;> simp

theorem partialDeriv_spatialRadius_eq (μ : Fin 4) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    partialDeriv spatialRadius μ x =
      if μ = 0 then 0 else x μ / spatialRadius x := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr_diff : DifferentiableAt ℝ spatialRadius x :=
    (contDiffAt_spatialRadius 1 hx).differentiableAt one_ne_zero
  have hsq_eq : (fun y => spatialRadius y * spatialRadius y) =ᶠ[𝓝 x] spatialRadiusSq := by
    filter_upwards [spatialNonzero_mem_nhds hx] with y hy
    change Real.sqrt (spatialRadiusSq y) * Real.sqrt (spatialRadiusSq y) = spatialRadiusSq y
    exact Real.mul_self_sqrt (le_of_lt hy)
  have hpd : partialDeriv (fun y => spatialRadius y * spatialRadius y) μ x =
      partialDeriv spatialRadiusSq μ x := by
    rw [partialDeriv, partialDeriv, hsq_eq.fderiv_eq]
  rw [partialDeriv_mul hr_diff hr_diff μ, partialDeriv_spatialRadiusSq_eq] at hpd
  fin_cases μ <;> simp at hpd ⊢
  · exact mul_eq_zero.mp (by linarith : 2 * spatialRadius x * partialDeriv spatialRadius 0 x = 0)
      |>.resolve_left (by positivity)
  · rw [eq_div_iff hr_ne]; linarith
  · rw [eq_div_iff hr_ne]; linarith
  · rw [eq_div_iff hr_ne]; linarith

theorem partialDeriv_div_fn {f g : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0)
    (μ : Fin 4) :
    partialDeriv (fun y => f y / g y) μ x =
      (partialDeriv f μ x * g x - f x * partialDeriv g μ x) / (g x ^ 2) := by
  have hq_diff : DifferentiableAt ℝ (fun y => f y / g y) x := by
    have hinv : DifferentiableAt ℝ (fun y => (g y)⁻¹) x := hg.inv hg0
    simpa [div_eq_mul_inv] using hf.fun_mul hinv
  have hprod : (fun y => (f y / g y) * g y) =ᶠ[𝓝 x] f := by
    have hopen : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.continuousAt.eventually_ne hg0
    filter_upwards [hopen] with y hy
    exact div_mul_cancel₀ (f y) hy
  have hpd : partialDeriv (fun y => (f y / g y) * g y) μ x = partialDeriv f μ x := by
    rw [partialDeriv, partialDeriv, hprod.fderiv_eq]
  rw [partialDeriv_mul hq_diff hg μ] at hpd
  have hg2 : g x ^ 2 ≠ 0 := pow_ne_zero 2 hg0
  rw [eq_div_iff hg2]
  have h1 : partialDeriv (fun y => f y / g y) μ x * g x =
      partialDeriv f μ x - (f x / g x) * partialDeriv g μ x := by linarith
  calc partialDeriv (fun y => f y / g y) μ x * g x ^ 2
      = (partialDeriv (fun y => f y / g y) μ x * g x) * g x := by ring
    _ = (partialDeriv f μ x - (f x / g x) * partialDeriv g μ x) * g x := by rw [h1]
    _ = partialDeriv f μ x * g x - (f x / g x * g x) * partialDeriv g μ x := by ring
    _ = partialDeriv f μ x * g x - f x * partialDeriv g μ x := by
        rw [div_mul_cancel₀ (f x) hg0]

theorem partialDeriv_fgVShiftCartesianAngle_eq {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (μ : Fin 4) :
    partialDeriv fgVShiftCartesianAngle μ x =
      let t := x 0
      let r := spatialRadius x
      if μ = 0 then
        3 * (r ^ 2 - 2 * t * r - t ^ 2) * x 3 / (2 * r ^ 4)
      else
        ((-5 * r ^ 3 - 6 * t * r ^ 2 + 9 * t ^ 2 * r + 4 * t ^ 3) * x μ * x 3 +
          (if μ = 3 then 1 else 0) * r ^ 2 * (t + r) * (5 * r ^ 2 - 2 * t * r - t ^ 2)) /
          (2 * r ^ 6) := by
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt
  have hr2_d : DifferentiableAt ℝ spatialRadiusSq x :=
    (contDiffAt_spatialRadiusSq 1 x).differentiableAt one_ne_zero
  have hr_d : DifferentiableAt ℝ spatialRadius x :=
    (contDiffAt_spatialRadius 1 hx).differentiableAt one_ne_zero
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr2_eq : spatialRadiusSq x = spatialRadius x ^ 2 :=
    (Real.sq_sqrt (le_of_lt hx)).symm
  let A : Spacetime4 → ℝ := fun y => y 0 + spatialRadius y
  let B : Spacetime4 → ℝ := fun y =>
    5 * spatialRadiusSq y - 2 * y 0 * spatialRadius y - y 0 ^ 2
  let N : Spacetime4 → ℝ := fun y => A y * B y * y 3
  let D : Spacetime4 → ℝ := fun y => 2 * spatialRadiusSq y ^ 2
  have hA_d : DifferentiableAt ℝ A x := (hc 0).fun_add hr_d
  have hB_d : DifferentiableAt ℝ B x :=
    (((differentiableAt_const 5).fun_mul hr2_d).fun_sub
      (((differentiableAt_const 2).fun_mul (hc 0)).fun_mul hr_d)).fun_sub
      ((hc 0).pow 2)
  have hN_d : DifferentiableAt ℝ N x := (hA_d.fun_mul hB_d).fun_mul (hc 3)
  have hD_d : DifferentiableAt ℝ D x :=
    (differentiableAt_const 2).fun_mul (hr2_d.pow 2)
  have hD0 : D x ≠ 0 := by
    dsimp [D]; have : 0 < spatialRadiusSq x := hx; positivity
  have hA_pd : partialDeriv A μ x =
      (if μ = 0 then 1 else 0) + (if μ = 0 then 0 else x μ / spatialRadius x) := by
    dsimp [A]
    rw [partialDeriv_add (hc 0) hr_d μ, partialDeriv_coord, partialDeriv_spatialRadius_eq μ hx]
  have hB_pd : partialDeriv B μ x =
      5 * (if μ = 0 then 0 else 2 * x μ) -
        (2 * (if μ = 0 then 1 else 0) * spatialRadius x +
          2 * x 0 * (if μ = 0 then 0 else x μ / spatialRadius x)) -
        2 * x 0 * (if μ = 0 then 1 else 0) := by
    have hB_rew : B = fun y =>
        (5 * spatialRadiusSq y - (2 * y 0) * spatialRadius y) - y 0 * y 0 := by
      funext y; dsimp [B]; ring
    rw [hB_rew,
      partialDeriv_sub
        (((differentiableAt_const 5).fun_mul hr2_d).fun_sub
          (((differentiableAt_const 2).fun_mul (hc 0)).fun_mul hr_d))
        ((hc 0).fun_mul (hc 0)) μ,
      partialDeriv_sub
        ((differentiableAt_const 5).fun_mul hr2_d)
        (((differentiableAt_const 2).fun_mul (hc 0)).fun_mul hr_d) μ,
      partialDeriv_mul (differentiableAt_const 5) hr2_d μ,
      partialDeriv_mul ((differentiableAt_const 2).fun_mul (hc 0)) hr_d μ,
      partialDeriv_mul (differentiableAt_const 2) (hc 0) μ,
      partialDeriv_mul (hc 0) (hc 0) μ,
      partialDeriv_const, partialDeriv_const,
      partialDeriv_coord, partialDeriv_spatialRadiusSq_eq, partialDeriv_spatialRadius_eq μ hx]
    ring
  have hD_pd : partialDeriv D μ x =
      4 * spatialRadiusSq x * (if μ = 0 then 0 else 2 * x μ) := by
    have hD_rew : D = fun y => 2 * (spatialRadiusSq y * spatialRadiusSq y) := by
      funext y; dsimp [D]; ring
    rw [hD_rew,
      partialDeriv_mul (differentiableAt_const 2) (hr2_d.fun_mul hr2_d) μ,
      partialDeriv_mul hr2_d hr2_d μ,
      partialDeriv_const, partialDeriv_spatialRadiusSq_eq]
    ring
  have hN_pd : partialDeriv N μ x =
      (partialDeriv A μ x * B x + A x * partialDeriv B μ x) * x 3 +
        A x * B x * (if μ = 3 then 1 else 0) := by
    dsimp [N]
    rw [partialDeriv_mul (hA_d.fun_mul hB_d) (hc 3) μ,
      partialDeriv_mul hA_d hB_d μ, partialDeriv_coord]
  change partialDeriv (fun y => N y / D y) μ x = _
  rw [partialDeriv_div_fn hN_d hD_d hD0 μ, hN_pd, hA_pd, hB_pd, hD_pd]
  dsimp [A, B, N, D]
  rw [hr2_eq]
  fin_cases μ <;>
    (simp
     field_simp [hr_ne]
     ring)

theorem partialDeriv_fgVDNGaugeVec_eq {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (α μ : Fin 4) :
    partialDeriv (fun y => fgVDNGaugeVec y α) μ x =
      partialDeriv fgVShiftCartesianAngle μ x * azimuthalKillingVec x α +
        fgVShiftCartesianAngle x *
          (if α = 1 ∧ μ = 2 then -1 else if α = 2 ∧ μ = 1 then 1 else 0) := by
  have hφ_d : DifferentiableAt ℝ fgVShiftCartesianAngle x :=
    (contDiffAt_fgVShiftCartesianAngle 1 hx).differentiableAt one_ne_zero
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt
  have hξ_d : DifferentiableAt ℝ (fun y => azimuthalKillingVec y α) x := by
    fin_cases α <;> dsimp [azimuthalKillingVec]
    · exact differentiableAt_const 0
    · exact (hc 2).neg
    · exact hc 1
    · exact differentiableAt_const 0
  have hξ_pd : partialDeriv (fun y => azimuthalKillingVec y α) μ x =
      if α = 1 ∧ μ = 2 then -1 else if α = 2 ∧ μ = 1 then 1 else 0 := by
    have hneg2 : partialDeriv (fun y : Spacetime4 => -y 2) μ x =
        -partialDeriv (fun y : Spacetime4 => y 2) μ x := by
      have hrew : (fun y : Spacetime4 => -y 2) = fun y => (-1 : ℝ) * y 2 := by
        funext y; ring
      rw [hrew, partialDeriv_mul (differentiableAt_const (-1)) (hc 2) μ,
        partialDeriv_const, zero_mul, zero_add]
      ring
    fin_cases α
    · dsimp [azimuthalKillingVec]; simp [partialDeriv_const]
    · dsimp [azimuthalKillingVec]; rw [hneg2]; fin_cases μ <;> simp [partialDeriv_coord]
    · dsimp [azimuthalKillingVec]; fin_cases μ <;> simp [partialDeriv_coord]
    · dsimp [azimuthalKillingVec]; simp [partialDeriv_const]
  change partialDeriv (fun y => fgVShiftCartesianAngle y * azimuthalKillingVec y α) μ x = _
  rw [partialDeriv_mul hφ_d hξ_d μ, hξ_pd]

/-- Exact incoming double-null gauge condition `(g_vDN^lin · L_-)(x) = 0` everywhere on `{r > 0}`
(corresponding to `(g_vDN^lin)_{uu} = 0` and `(g_vDN^lin)_{uA} = 0`). -/
theorem fgVDNLinearWave_mulVec_incomingNullGen {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    Matrix.mulVec (fgVDNLinearWave x) (incomingNullGen x) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  have hr2_def : spatialRadiusSq x = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := rfl
  have hr2_eq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = spatialRadius x ^ 2 := by
    rw [← hr2_def]; exact (Real.sq_sqrt (le_of_lt hx)).symm
  ext μ
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [fgVDNLinearWave, Matrix.add_apply, lieDerivMetric, Matrix.of_apply,
    partialDeriv_const, mul_zero, zero_add, Fin.sum_univ_four,
    partialDeriv_fgVDNGaugeVec_eq hx, partialDeriv_fgVShiftCartesianAngle_eq hx,
    fgAxialQuadrupoleWave, fgWaveFactor1, fgVShiftCartesianAngle,
    azimuthalKillingVec, incomingNullGen, minkowskiMetric]
  rw [show spatialRadiusSq x = spatialRadius x ^ 2 from (Real.sq_sqrt (le_of_lt hx)).symm]
  fin_cases μ
  · simp; field_simp [hr_ne]; ring
  · simp; field_simp [hr_ne]
    linear_combination
      (-x 2 * x 3 * (6 * spatialRadius x ^ 2 * x 0 + 2 * spatialRadius x ^ 3 - 4 * x 0 ^ 3)) *
        hr2_eq
  · simp; field_simp [hr_ne]
    linear_combination
      (x 1 * x 3 * (6 * spatialRadius x ^ 2 * x 0 + 2 * spatialRadius x ^ 3 - 4 * x 0 ^ 3)) *
        hr2_eq
  · simp; field_simp [hr_ne]; ring

/-- Exact outgoing double-null gauge condition `g_vDN^lin(L_+, L_+)(x) = 0` everywhere on `{r > 0}`
(corresponding to `(g_vDN^lin)_{vv} = 0`). -/
theorem fgVDNLinearWave_quad_outgoingNullGen {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    dotProduct (outgoingNullGen x)
      (Matrix.mulVec (fgVDNLinearWave x) (outgoingNullGen x)) = 0 := by
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    fgVDNLinearWave, Matrix.add_apply, lieDerivMetric, Matrix.of_apply,
    partialDeriv_const, mul_zero, zero_add,
    partialDeriv_fgVDNGaugeVec_eq hx, partialDeriv_fgVShiftCartesianAngle_eq hx,
    fgAxialQuadrupoleWave, fgWaveFactor1, fgVShiftCartesianAngle,
    azimuthalKillingVec, outgoingNullGen, minkowskiMetric]
  rw [show spatialRadiusSq x = spatialRadius x ^ 2 from (Real.sq_sqrt (le_of_lt hx)).symm]
  simp
  field_simp [hr_ne]
  ring

/-- Incoming Fefferman–Graham seed normalization `g_vDN^lin|_{t = -r} = 0` on `IncomingNullCone`
(corresponding to `δΩ|_{v=0} = 0`, `δb|_{v=0} = 0`, and `δg_slash|_{v=0} = 0`). -/
theorem fgVDNLinearWave_eq_zero_on_incomingNullCone {x : Spacetime4}
    (hx : x ∈ IncomingNullCone) :
    fgVDNLinearWave x = 0 := by
  have hx_sp : x ∈ SpatialNonzero := hx.1
  have hr_pos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx_sp
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hr_pos
  ext μ ν
  simp only [fgVDNLinearWave, Matrix.add_apply, Matrix.zero_apply,
    lieDerivMetric, Matrix.of_apply, partialDeriv_const, mul_zero, zero_add, Fin.sum_univ_four,
    partialDeriv_fgVDNGaugeVec_eq hx_sp, partialDeriv_fgVShiftCartesianAngle_eq hx_sp,
    fgAxialQuadrupoleWave, fgWaveFactor1, fgVShiftCartesianAngle,
    azimuthalKillingVec, minkowskiMetric]
  rw [show spatialRadiusSq x = spatialRadius x ^ 2 from (Real.sq_sqrt (le_of_lt hx_sp)).symm,
    hx.2]
  fin_cases μ <;> fin_cases ν <;> (simp; try (field_simp [hr_ne]; ring))

/-- Exact finite-`ε` invariance of `g(K, K)` under `azimuthalShiftMap (-ε)`:
because `Ψ_{-ε}` commutes with homothetic dilations `x ↦ c • x`, its differential maps `K(x)`
to `K(Ψ_{-ε}(x))`, so `(Ψ_{-ε}^* g)_x(K(x), K(x)) = g_{Ψ_{-ε}(x)}(K(Ψ_{-ε}(x)), K(Ψ_{-ε}(x)))`. -/
theorem pullbackMetric_azimuthalShiftMap_homotheticVec_quad (ε : ℝ)
    (g : Spacetime4 → MetricTensor4) {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    dotProduct (homotheticVec x)
      (Matrix.mulVec (pullbackMetric (azimuthalShiftMap (-ε)) g x) (homotheticVec x)) =
    dotProduct (homotheticVec (azimuthalShiftMap (-ε) x))
      (Matrix.mulVec (g (azimuthalShiftMap (-ε) x))
        (homotheticVec (azimuthalShiftMap (-ε) x))) := by
  have hJK : Matrix.mulVec (jacobianMat (azimuthalShiftMap (-ε)) x) (homotheticVec x) =
      homotheticVec (azimuthalShiftMap (-ε) x) := by
    ext α
    rw [Matrix.mulVec, dotProduct]
    simpa [homotheticVec, mul_comm] using radialDeriv_azimuthalShiftMap (-ε) hx α
  simp only [pullbackMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.transpose_apply]
  have h0 := congrFun hJK 0
  have h1 := congrFun hJK 1
  have h2 := congrFun hJK 2
  have h3 := congrFun hJK 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  rw [← h0, ← h1, ← h2, ← h3]
  ring

/-! ## Part 2: `BoundedC2Ambient` Algebra, Smoothness, and Compactness Bounds on `W₁` -/

/-- Ambient `C²` bound on `UnitRadiusDoubleConeSlice` (`W₁`) for scalar functions `C²` on the
open neighborhood `SpatialNonzero ⊇ SelfSimilarDoubleCone`. -/
def BoundedC2Ambient (f : Spacetime4 → ℝ) (B : ℝ) : Prop :=
  (∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 f z) ∧
  ∀ x ∈ UnitRadiusDoubleConeSlice,
    |f x| ≤ B ∧
    (∀ κ : Fin 4, |partialDeriv f κ x| ≤ B) ∧
    (∀ κ τ : Fin 4, |partialDeriv (fun y => partialDeriv f κ y) τ x| ≤ B)

theorem samplePoint_mem_unitRadiusDoubleConeSlice :
    (![0, 1, 0, 0] : Spacetime4) ∈ UnitRadiusDoubleConeSlice := by
  refine ⟨?_, ?_⟩
  · simp [spatialRadiusSq]
  · norm_num

theorem BoundedC2Ambient.nonneg {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) : 0 ≤ B :=
  le_trans (abs_nonneg _) (hf.2 _ samplePoint_mem_unitRadiusDoubleConeSlice).1

theorem unitRadiusDoubleConeSlice_subset_spatialNonzero {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) : x ∈ SpatialNonzero := by
  change 0 < spatialRadiusSq x
  rw [hx.1]
  norm_num

theorem BoundedC2Ambient.congr_spatialNonzero {f g : Spacetime4 → ℝ} {B : ℝ}
    (hg : BoundedC2Ambient g B) (hfg : ∀ z ∈ SpatialNonzero, f z = g z) :
    BoundedC2Ambient f B := by
  have hev : ∀ z ∈ SpatialNonzero, f =ᶠ[𝓝 z] g := by
    intro z hz
    filter_upwards [spatialNonzero_mem_nhds hz] with w hw
    exact hfg w hw
  refine ⟨fun z hz => (hg.1 z hz).congr_of_eventuallyEq (hev z hz), fun x hx => ?_⟩
  have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hg.2 x hx with ⟨h0, h1, h2⟩
  have h1_ev : ∀ κ : Fin 4,
      (fun y => partialDeriv f κ y) =ᶠ[𝓝 x] fun y => partialDeriv g κ y := by
    intro κ
    filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
    rw [partialDeriv, partialDeriv, (hev y hy).fderiv_eq]
  refine ⟨by rw [hfg x hx_sp]; exact h0, fun κ => ?_, fun κ τ => ?_⟩
  · have h1_pt : partialDeriv f κ x = partialDeriv g κ x := (h1_ev κ).self_of_nhds
    rw [h1_pt]; exact h1 κ
  · rw [partialDeriv, (h1_ev κ).fderiv_eq]; exact h2 κ τ

theorem BoundedC2Ambient.mono {f : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2Ambient f B₁) (hB : B₁ ≤ B₂) : BoundedC2Ambient f B₂ := by
  refine ⟨hf.1, fun x hx => ?_⟩
  rcases hf.2 x hx with ⟨h0, h1, h2⟩
  exact ⟨le_trans h0 hB, fun κ => le_trans (h1 κ) hB, fun κ τ => le_trans (h2 κ τ) hB⟩

theorem BoundedC2Ambient.differentiableAt {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) {z : Spacetime4} (hz : z ∈ SpatialNonzero) :
    DifferentiableAt ℝ f z :=
  (hf.1 z hz).differentiableAt (by norm_num)

theorem BoundedC2Ambient.differentiableAt_pd {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) {z : Spacetime4} (hz : z ∈ SpatialNonzero) (κ : Fin 4) :
    DifferentiableAt ℝ (fun y => partialDeriv f κ y) z := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single κ (1 : ℝ))
  exact L.differentiableAt.comp z
    (((hf.1 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem BoundedC2Ambient.const (c : ℝ) : BoundedC2Ambient (fun _ => c) |c| := by
  refine ⟨fun _ _ => contDiffAt_const, fun _ _ => ⟨le_rfl, fun κ => ?_, fun κ τ => ?_⟩⟩
  · rw [partialDeriv_const, abs_zero]; exact abs_nonneg c
  · have h : (fun y => partialDeriv (fun _ => c) κ y) = fun _ => 0 := by
      funext y; exact partialDeriv_const c κ y
    rw [h, partialDeriv_const, abs_zero]; exact abs_nonneg c

theorem BoundedC2Ambient.add {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2Ambient f B₁) (hg : BoundedC2Ambient g B₂) :
    BoundedC2Ambient (fun x => f x + g x) (B₁ + B₂) := by
  refine ⟨fun z hz => (hf.1 z hz).add (hg.1 z hz), fun x hx => ?_⟩
  have hx_sp : x ∈ SpatialNonzero := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hf.2 x hx with ⟨hf0, hf1, hf2⟩
  rcases hg.2 x hx with ⟨hg0, hg1, hg2⟩
  refine ⟨le_trans (abs_add_le _ _) (add_le_add hf0 hg0), fun κ => ?_, fun κ τ => ?_⟩
  · rw [partialDeriv_add (hf.differentiableAt hx_sp) (hg.differentiableAt hx_sp) κ]
    exact le_trans (abs_add_le _ _) (add_le_add (hf1 κ) (hg1 κ))
  · have hev : (fun y => partialDeriv (fun w => f w + g w) κ y) =ᶠ[𝓝 x]
        fun y => partialDeriv f κ y + partialDeriv g κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact partialDeriv_add (hf.differentiableAt hy) (hg.differentiableAt hy) κ
    rw [partialDeriv, hev.fderiv_eq]
    change |partialDeriv (fun y => partialDeriv f κ y + partialDeriv g κ y) τ x| ≤ _
    rw [partialDeriv_add (hf.differentiableAt_pd hx_sp κ) (hg.differentiableAt_pd hx_sp κ) τ]
    exact le_trans (abs_add_le _ _) (add_le_add (hf2 κ τ) (hg2 κ τ))

theorem BoundedC2Ambient.const_mul (c : ℝ) {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) :
    BoundedC2Ambient (fun x => c * f x) (|c| * B) := by
  have hB := hf.nonneg
  refine ⟨fun z hz => contDiffAt_const.mul (hf.1 z hz), fun x hx => ?_⟩
  have hx_sp : x ∈ SpatialNonzero := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hf.2 x hx with ⟨hf0, hf1, hf2⟩
  have hpd1_eq : ∀ {y : Spacetime4}, y ∈ SpatialNonzero → ∀ κ : Fin 4,
      partialDeriv (fun w => c * f w) κ y = c * partialDeriv f κ y := by
    intro y hy κ
    rw [partialDeriv_mul (differentiableAt_const c) (hf.differentiableAt hy) κ,
      partialDeriv_const, zero_mul, zero_add]
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf0 (abs_nonneg c)
  · rw [hpd1_eq hx_sp κ, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf1 κ) (abs_nonneg c)
  · have hev : (fun y => partialDeriv (fun w => c * f w) κ y) =ᶠ[𝓝 x]
        fun y => c * partialDeriv f κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact hpd1_eq hy κ
    rw [partialDeriv, hev.fderiv_eq]
    change |partialDeriv (fun y => c * partialDeriv f κ y) τ x| ≤ _
    rw [partialDeriv_mul (differentiableAt_const c) (hf.differentiableAt_pd hx_sp κ) τ,
      partialDeriv_const, zero_mul, zero_add, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf2 κ τ) (abs_nonneg c)

theorem BoundedC2Ambient.neg {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) :
    BoundedC2Ambient (fun x => -f x) B := by
  have h := hf.const_mul (-1 : ℝ)
  have heq : (fun x => (-1 : ℝ) * f x) = fun x => -f x := by funext x; ring
  rw [heq, abs_neg, abs_one, one_mul] at h
  exact h

theorem BoundedC2Ambient.sub {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2Ambient f B₁) (hg : BoundedC2Ambient g B₂) :
    BoundedC2Ambient (fun x => f x - g x) (B₁ + B₂) := by
  have h := hf.add hg.neg
  simpa [sub_eq_add_neg] using h

theorem BoundedC2Ambient.mul {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2Ambient f B₁) (hg : BoundedC2Ambient g B₂) :
    BoundedC2Ambient (fun x => f x * g x) (4 * B₁ * B₂) := by
  have hB1 := hf.nonneg
  have hB2 := hg.nonneg
  refine ⟨fun z hz => (hf.1 z hz).mul (hg.1 z hz), fun x hx => ?_⟩
  have hx_sp : x ∈ SpatialNonzero := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hf.2 x hx with ⟨hf0, hf1, hf2⟩
  rcases hg.2 x hx with ⟨hg0, hg1, hg2⟩
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · rw [abs_mul]
    have hmul : |f x| * |g x| ≤ B₁ * B₂ :=
      mul_le_mul hf0 hg0 (abs_nonneg _) hB1
    nlinarith
  · rw [partialDeriv_mul (hf.differentiableAt hx_sp) (hg.differentiableAt hx_sp) κ]
    have p1 : |partialDeriv f κ x * g x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hf1 κ) hg0 (abs_nonneg _) hB1
    have p2 : |f x * partialDeriv g κ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul hf0 (hg1 κ) (abs_nonneg _) hB1
    have htri := abs_add_le (partialDeriv f κ x * g x) (f x * partialDeriv g κ x)
    nlinarith
  · have hev : (fun y => partialDeriv (fun w => f w * g w) κ y) =ᶠ[𝓝 x]
        fun y => partialDeriv f κ y * g y + f y * partialDeriv g κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact partialDeriv_mul (hf.differentiableAt hy) (hg.differentiableAt hy) κ
    rw [partialDeriv, hev.fderiv_eq]
    change |partialDeriv (fun y => partialDeriv f κ y * g y + f y * partialDeriv g κ y) τ x| ≤ _
    rw [partialDeriv_add
      ((hf.differentiableAt_pd hx_sp κ).fun_mul (hg.differentiableAt hx_sp))
      ((hf.differentiableAt hx_sp).fun_mul (hg.differentiableAt_pd hx_sp κ)) τ,
      partialDeriv_mul (hf.differentiableAt_pd hx_sp κ) (hg.differentiableAt hx_sp) τ,
      partialDeriv_mul (hf.differentiableAt hx_sp) (hg.differentiableAt_pd hx_sp κ) τ]
    have p1 : |partialDeriv (fun y => partialDeriv f κ y) τ x * g x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hf2 κ τ) hg0 (abs_nonneg _) hB1
    have p2 : |partialDeriv f κ x * partialDeriv g τ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hf1 κ) (hg1 τ) (abs_nonneg _) hB1
    have p3 : |partialDeriv f τ x * partialDeriv g κ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hf1 τ) (hg1 κ) (abs_nonneg _) hB1
    have p4 : |f x * partialDeriv (fun y => partialDeriv g κ y) τ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul hf0 (hg2 κ τ) (abs_nonneg _) hB1
    have t1 := abs_add_le
      (partialDeriv (fun y => partialDeriv f κ y) τ x * g x)
      (partialDeriv f κ x * partialDeriv g τ x)
    have t2 := abs_add_le
      (partialDeriv f τ x * partialDeriv g κ x)
      (f x * partialDeriv (fun y => partialDeriv g κ y) τ x)
    have t3 := abs_add_le
      (partialDeriv (fun y => partialDeriv f κ y) τ x * g x +
        partialDeriv f κ x * partialDeriv g τ x)
      (partialDeriv f τ x * partialDeriv g κ x +
        f x * partialDeriv (fun y => partialDeriv g κ y) τ x)
    nlinarith

theorem BoundedC2Ambient.fin4_sum {F : Fin 4 → Spacetime4 → ℝ} {B : ℝ}
    (hF : ∀ i : Fin 4, BoundedC2Ambient (F i) B) :
    BoundedC2Ambient (fun x => ∑ i : Fin 4, F i x) (4 * B) := by
  have heq : (fun x => ∑ i : Fin 4, F i x) =
      fun x => ((F 0 x + F 1 x) + F 2 x) + F 3 x := by
    funext x; rw [Fin.sum_univ_four]
  rw [heq]
  have h := (((hF 0).add (hF 1)).add (hF 2)).add (hF 3)
  exact h.mono (by linarith)

theorem exists_boundedC2Ambient {f : Spacetime4 → ℝ}
    (hf : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 f z) :
    ∃ M : ℝ, 1 ≤ M ∧ BoundedC2Ambient f M := by
  have hslice_sp : ∀ x ∈ UnitRadiusDoubleConeSlice, x ∈ SpatialNonzero :=
    fun _ hx => unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  have hc0 : ContinuousOn f UnitRadiusDoubleConeSlice :=
    fun x hx => (hf x (hslice_sp x hx)).continuousAt.continuousWithinAt
  have hpd1_c1 : ∀ (κ : Fin 4) {z : Spacetime4}, z ∈ SpatialNonzero →
      ContDiffAt ℝ 1 (fun y => partialDeriv f κ y) z := by
    intro κ z hz
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single κ (1 : ℝ))
    exact L.contDiff.contDiffAt.comp z ((hf z hz).fderiv_right (m := 1) (by norm_num))
  have hc1 : ∀ κ : Fin 4, ContinuousOn (fun x => partialDeriv f κ x) UnitRadiusDoubleConeSlice :=
    fun κ x hx => (hpd1_c1 κ (hslice_sp x hx)).continuousAt.continuousWithinAt
  have hc2 : ∀ κ τ : Fin 4,
      ContinuousOn (fun x => partialDeriv (fun y => partialDeriv f κ y) τ x)
        UnitRadiusDoubleConeSlice := by
    intro κ τ x hx
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single τ (1 : ℝ))
    have hc0_at : ContDiffAt ℝ 0 (fun z => partialDeriv (fun y => partialDeriv f κ y) τ z) x :=
      L.contDiff.contDiffAt.comp x
        ((hpd1_c1 κ (hslice_sp x hx)).fderiv_right (m := 0) (by norm_num))
    exact hc0_at.continuousAt.continuousWithinAt
  let Φsum : Spacetime4 → ℝ := fun x =>
    |f x| + (∑ κ : Fin 4, |partialDeriv f κ x|) +
      (∑ κ : Fin 4, ∑ τ : Fin 4, |partialDeriv (fun y => partialDeriv f κ y) τ x|)
  have hΦ_cont : ContinuousOn Φsum UnitRadiusDoubleConeSlice := by
    refine ((hc0.abs).add (continuousOn_finsetSum Finset.univ fun κ _ => (hc1 κ).abs)).add ?_
    exact continuousOn_finsetSum Finset.univ fun κ _ =>
      continuousOn_finsetSum Finset.univ fun τ _ => (hc2 κ τ).abs
  obtain ⟨M₀, hM₀⟩ := isCompact_unitRadiusDoubleConeSlice.exists_bound_of_continuousOn hΦ_cont
  let M : ℝ := max 1 M₀
  refine ⟨M, le_max_left 1 M₀, hf, fun x hx => ?_⟩
  have hΦ_le : Φsum x ≤ M := by
    have hnorm := hM₀ x hx
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans (le_trans (le_abs_self _) hnorm) (le_max_right 1 M₀)
  have hsum1_nn : 0 ≤ ∑ κ : Fin 4, |partialDeriv f κ x| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum2_nn : 0 ≤ ∑ κ : Fin 4, ∑ τ : Fin 4,
      |partialDeriv (fun y => partialDeriv f κ y) τ x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · dsimp [Φsum] at hΦ_le; linarith
  · have hsingle : |partialDeriv f κ x| ≤ ∑ κ' : Fin 4, |partialDeriv f κ' x| :=
      Finset.single_le_sum (f := fun κ' : Fin 4 => |partialDeriv f κ' x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ κ)
    have hval_nn : 0 ≤ |f x| := abs_nonneg _
    dsimp [Φsum] at hΦ_le; linarith
  · have hsingle1 :
        |partialDeriv (fun y => partialDeriv f κ y) τ x| ≤
          ∑ τ' : Fin 4, |partialDeriv (fun y => partialDeriv f κ y) τ' x| :=
      Finset.single_le_sum
        (f := fun τ' : Fin 4 => |partialDeriv (fun y => partialDeriv f κ y) τ' x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
    have hsingle2 :
        (∑ τ' : Fin 4, |partialDeriv (fun y => partialDeriv f κ y) τ' x|) ≤
          ∑ κ' : Fin 4, ∑ τ' : Fin 4,
            |partialDeriv (fun y => partialDeriv f κ' y) τ' x| :=
      Finset.single_le_sum
        (f := fun κ' : Fin 4 => ∑ τ' : Fin 4,
          |partialDeriv (fun y => partialDeriv f κ' y) τ' x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ κ)
    have hval_nn : 0 ≤ |f x| := abs_nonneg _
    dsimp [Φsum] at hΦ_le; linarith

theorem partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt
    {f : Spacetime4 → ℝ} {y : Spacetime4} (hy : y ∈ SelfSimilarDoubleCone)
    (hf : DifferentiableAt ℝ f y) (κ : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone f κ y = partialDeriv f κ y := by
  rw [partialDerivWithin, partialDeriv,
    hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_selfSimilarDoubleCone y hy)]

theorem boundedC2WithinOnUnitSlice_of_boundedC2Ambient
    {k : Spacetime4 → MetricTensor4} {B : ℝ}
    (hk : ∀ μ ν : Fin 4, BoundedC2Ambient (fun x => k x μ ν) B) :
    BoundedC2WithinOnUnitSlice k B := by
  intro x hx μ ν
  have hx_cone : x ∈ SelfSimilarDoubleCone := by
    refine ⟨?_, ?_⟩
    · rw [hx.1]; norm_num
    · rw [hx.1]; have h1 := abs_le.mp hx.2; nlinarith
  have hx_sp : x ∈ SpatialNonzero := selfSimilarDoubleCone_subset_spatialNonzero hx_cone
  rcases (hk μ ν).2 x hx with ⟨h0, h1, h2⟩
  refine ⟨h0, fun κ => ?_, fun κ τ => ?_⟩
  · rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx_cone
      ((hk μ ν).differentiableAt hx_sp) κ]
    exact h1 κ
  · have hev : (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => k y μ ν) κ z) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun z => partialDeriv (fun y => k y μ ν) κ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hz
        ((hk μ ν).differentiableAt (selfSimilarDoubleCone_subset_spatialNonzero hz)) κ
    rw [partialDerivWithin, hev.fderivWithin_eq (hev.self_of_nhdsWithin hx_cone)]
    change |partialDerivWithin SelfSimilarDoubleCone
      (fun z => partialDeriv (fun y => k y μ ν) κ z) τ x| ≤ B
    rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx_cone
      ((hk μ ν).differentiableAt_pd hx_sp κ) τ]
    exact h2 κ τ

theorem contDiffAt_fgVDNGaugeVec_coord (n : WithTop ℕ∞) (α : Fin 4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n (fun y => fgVDNGaugeVec y α) x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ n (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt
  have hφ : ContDiffAt ℝ n fgVShiftCartesianAngle x :=
    contDiffAt_fgVShiftCartesianAngle n hx
  fin_cases α <;> dsimp [fgVDNGaugeVec, azimuthalKillingVec]
  · simpa using contDiffAt_const
  · simpa using hφ.mul (hc 2).neg
  · simpa using hφ.mul (hc 1)
  · simpa using contDiffAt_const

theorem contDiffAt_fgAxialQuadrupoleWave_entry (n : WithTop ℕ∞) (μ ν : Fin 4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n (fun y => fgAxialQuadrupoleWave y μ ν) x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ n (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ n spatialRadiusSq x := contDiffAt_spatialRadiusSq n x
  have hr : ContDiffAt ℝ n spatialRadius x := contDiffAt_spatialRadius n hx
  have hr5_ne : 2 * spatialRadius x ^ 5 ≠ 0 := by
    have : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
    positivity
  have hpref : ContDiffAt ℝ n
      (fun y : Spacetime4 => (3 : ℝ) * y 3 / (2 * spatialRadius y ^ 5)) x :=
    (contDiffAt_const.mul (hc 3)).div (contDiffAt_const.mul (hr.pow 5)) hr5_ne
  have hv1 : ∀ α : Fin 4, ContDiffAt ℝ n (fun y => fgWaveFactor1 y α) x := by
    intro α
    fin_cases α <;> dsimp [fgWaveFactor1]
    · exact hpref.mul ((hc 0).mul (((hc 0).pow 2).add hr2))
    · exact hpref.neg.mul (((contDiffAt_const.mul ((hc 0).pow 2)).sub hr2).mul (hc 1))
    · exact hpref.neg.mul (((contDiffAt_const.mul ((hc 0).pow 2)).sub hr2).mul (hc 2))
    · exact hpref.neg.mul (((contDiffAt_const.mul ((hc 0).pow 2)).sub hr2).mul (hc 3))
  have hv2 : ∀ α : Fin 4, ContDiffAt ℝ n (fun y => azimuthalKillingVec y α) x := by
    intro α
    fin_cases α <;> dsimp [azimuthalKillingVec]
    · exact contDiffAt_const
    · exact (hc 2).neg
    · exact hc 1
    · exact contDiffAt_const
  dsimp [fgAxialQuadrupoleWave]
  exact ((hv1 μ).mul (hv2 ν)).add ((hv2 μ).mul (hv1 ν))

theorem contDiffAt_fgVDNLinearWave_entry (m : ℕ) (μ ν : Fin 4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ m (fun y => fgVDNLinearWave y μ ν) x := by
  have hX_pd : ∀ α κ : Fin 4,
      ContDiffAt ℝ m (fun y => partialDeriv (fun z => fgVDNGaugeVec z α) κ y) x := by
    intro α κ
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single κ (1 : ℝ))
    have hc : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun z => fgVDNGaugeVec z α) x :=
      contDiffAt_fgVDNGaugeVec_coord ((m + 1 : ℕ) : WithTop ℕ∞) α hx
    have hf1 : ContDiffAt ℝ m (fderiv ℝ (fun z => fgVDNGaugeVec z α)) x :=
      hc.fderiv_right (m := (m : ℕ∞)) (by norm_cast)
    exact L.contDiff.contDiffAt.comp x hf1
  have hrew : (fun y => fgVDNLinearWave y μ ν) =
      fun y => fgAxialQuadrupoleWave y μ ν +
        ∑ α : Fin 4,
          (minkowskiMetric α ν * partialDeriv (fun z => fgVDNGaugeVec z α) μ y +
            minkowskiMetric μ α * partialDeriv (fun z => fgVDNGaugeVec z α) ν y) := by
    funext y
    simp [fgVDNLinearWave, lieDerivMetric, partialDeriv_const]
  rw [hrew]
  refine (contDiffAt_fgAxialQuadrupoleWave_entry m μ ν hx).add ?_
  have hsum : (fun y => ∑ α : Fin 4,
        (minkowskiMetric α ν * partialDeriv (fun z => fgVDNGaugeVec z α) μ y +
          minkowskiMetric μ α * partialDeriv (fun z => fgVDNGaugeVec z α) ν y)) =
      fun y =>
        (((minkowskiMetric 0 ν * partialDeriv (fun z => fgVDNGaugeVec z 0) μ y +
            minkowskiMetric μ 0 * partialDeriv (fun z => fgVDNGaugeVec z 0) ν y) +
          (minkowskiMetric 1 ν * partialDeriv (fun z => fgVDNGaugeVec z 1) μ y +
            minkowskiMetric μ 1 * partialDeriv (fun z => fgVDNGaugeVec z 1) ν y)) +
         (minkowskiMetric 2 ν * partialDeriv (fun z => fgVDNGaugeVec z 2) μ y +
            minkowskiMetric μ 2 * partialDeriv (fun z => fgVDNGaugeVec z 2) ν y)) +
        (minkowskiMetric 3 ν * partialDeriv (fun z => fgVDNGaugeVec z 3) μ y +
          minkowskiMetric μ 3 * partialDeriv (fun z => fgVDNGaugeVec z 3) ν y) := by
    funext y; rw [Fin.sum_univ_four]
  rw [hsum]
  have ht : ∀ α : Fin 4,
      ContDiffAt ℝ m
        (fun y => minkowskiMetric α ν * partialDeriv (fun z => fgVDNGaugeVec z α) μ y +
          minkowskiMetric μ α * partialDeriv (fun z => fgVDNGaugeVec z α) ν y) x :=
    fun α => (contDiffAt_const.mul (hX_pd α μ)).add (contDiffAt_const.mul (hX_pd α ν))
  exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)

/-! ## Part 3: Quantitative `C²(W₁)` Second-Order `ε`-Taylor Pullback Bounds -/

theorem cos_sub_one_eq (u : ℝ) :
    Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
  have h1 : Real.cos (2 * (u / 2)) = 2 * Real.cos (u / 2) ^ 2 - 1 :=
    Real.cos_two_mul (u / 2)
  have h2 : Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (u / 2)
  have h3 : 2 * (u / 2) = u := by ring
  rw [h3] at h1
  linarith

theorem abs_cos_sub_one_le_abs (u : ℝ) :
    |Real.cos u - 1| ≤ |u| := by
  rw [cos_sub_one_eq]
  have hs1 : |Real.sin (u / 2)| ≤ 1 := Real.abs_sin_le_one (u / 2)
  have hs2 : |Real.sin (u / 2)| ≤ |u| / 2 := by
    simpa [abs_div] using (Real.abs_sin_le_abs : |Real.sin (u / 2)| ≤ |u / 2|)
  have hrew : |-2 * Real.sin (u / 2) ^ 2| = 2 * (|Real.sin (u / 2)| * |Real.sin (u / 2)|) := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_pow, sq]
  rw [hrew]
  have hmul : |Real.sin (u / 2)| * |Real.sin (u / 2)| ≤ 1 * (|u| / 2) :=
    mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one
  linarith

theorem abs_cos_sub_one_le_sq (u : ℝ) :
    |Real.cos u - 1| ≤ u ^ 2 := by
  rw [cos_sub_one_eq]
  have hs2 : |Real.sin (u / 2)| ≤ |u| / 2 := by
    simpa [abs_div] using (Real.abs_sin_le_abs : |Real.sin (u / 2)| ≤ |u / 2|)
  have hrew : |-2 * Real.sin (u / 2) ^ 2| = 2 * (|Real.sin (u / 2)| * |Real.sin (u / 2)|) := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_pow, sq]
  rw [hrew]
  have hmul : |Real.sin (u / 2)| * |Real.sin (u / 2)| ≤ (|u| / 2) * (|u| / 2) :=
    mul_le_mul hs2 hs2 (abs_nonneg _) (by positivity)
  have hsq : |u| * |u| = u ^ 2 := by rw [← sq_abs, sq]
  nlinarith [sq_nonneg u]

theorem abs_sin_sub_self_le_sq (u : ℝ) :
    |Real.sin u - u| ≤ u ^ 2 := by
  have hpos : ∀ {v : ℝ}, 0 < v → |Real.sin v - v| ≤ v ^ 2 := by
    intro v hv
    let f : ℝ → ℝ := fun t => Real.sin t - t
    have hdf : ∀ t : ℝ, HasDerivAt f (Real.cos t - 1) t :=
      fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    have hcont : ContinuousOn f (Set.Icc 0 v) :=
      fun t _ => (hdf t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 v) :=
      fun t _ => (hdf t).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hv hcont hdiff
    have hf0 : f 0 = 0 := by simp [f]
    have hdξ : deriv f ξ = Real.cos ξ - 1 := (hdf ξ).deriv
    rw [hf0, sub_zero, sub_zero, hdξ, eq_div_iff (ne_of_gt hv)] at hslope
    dsimp [f] at hslope
    rw [← hslope, abs_mul, abs_of_pos hv]
    have hcξ : |Real.cos ξ - 1| ≤ v := by
      calc |Real.cos ξ - 1| ≤ |ξ| := abs_cos_sub_one_le_abs ξ
        _ = ξ := abs_of_pos hξ.1
        _ ≤ v := le_of_lt hξ.2
    calc |Real.cos ξ - 1| * v ≤ v * v := mul_le_mul_of_nonneg_right hcξ (le_of_lt hv)
      _ = v ^ 2 := (sq v).symm
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hneg : 0 < -u := neg_pos.mpr hlt
    have h := hpos hneg
    have heq : Real.sin (-u) - (-u) = -(Real.sin u - u) := by
      rw [Real.sin_neg]; ring
    rw [heq, abs_neg, neg_sq] at h
    exact h
  · simp
  · exact hpos hgt

theorem partialDeriv_sin_comp {Φ : Spacetime4 → ℝ} (ε : ℝ) {y : Spacetime4}
    (hΦ : DifferentiableAt ℝ Φ y) (κ : Fin 4) :
    partialDeriv (fun w => Real.sin (ε * Φ w)) κ y =
      ε * Real.cos (ε * Φ y) * partialDeriv Φ κ y := by
  have h1 : HasFDerivAt (fun w => ε * Φ w) (ε • fderiv ℝ Φ y) y :=
    hΦ.hasFDerivAt.const_mul ε
  have h2 := (Real.hasDerivAt_sin (ε * Φ y)).comp_hasFDerivAt y h1
  change partialDeriv (Real.sin ∘ fun w => ε * Φ w) κ y = _
  rw [partialDeriv, h2.fderiv]
  simp [partialDeriv, smul_eq_mul]
  ring

theorem partialDeriv_cos_comp {Φ : Spacetime4 → ℝ} (ε : ℝ) {y : Spacetime4}
    (hΦ : DifferentiableAt ℝ Φ y) (κ : Fin 4) :
    partialDeriv (fun w => Real.cos (ε * Φ w)) κ y =
      -(ε * Real.sin (ε * Φ y)) * partialDeriv Φ κ y := by
  have h1 : HasFDerivAt (fun w => ε * Φ w) (ε • fderiv ℝ Φ y) y :=
    hΦ.hasFDerivAt.const_mul ε
  have h2 := (Real.hasDerivAt_cos (ε * Φ y)).comp_hasFDerivAt y h1
  change partialDeriv (Real.cos ∘ fun w => ε * Φ w) κ y = _
  rw [partialDeriv, h2.fderiv]
  simp [partialDeriv, smul_eq_mul]
  ring

theorem exists_fgVShift_c3_bound :
    ∃ M_Φ : ℝ, 1 ≤ M_Φ ∧
      BoundedC2Ambient fgVShiftCartesianAngle M_Φ ∧
      ∀ μ : Fin 4, BoundedC2Ambient (fun x => partialDeriv fgVShiftCartesianAngle μ x) M_Φ := by
  obtain ⟨M₀, hM₀_ge, hM₀⟩ :=
    exists_boundedC2Ambient (fun z hz => contDiffAt_fgVShiftCartesianAngle 2 hz)
  have hpd_c2 : ∀ μ : Fin 4, ∀ z ∈ SpatialNonzero,
      ContDiffAt ℝ 2 (fun y => partialDeriv fgVShiftCartesianAngle μ y) z := by
    intro μ z hz
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
    exact L.contDiff.contDiffAt.comp z
      ((contDiffAt_fgVShiftCartesianAngle 3 hz).fderiv_right (m := 2) (by norm_num))
  obtain ⟨M₁0, _, h10⟩ := exists_boundedC2Ambient (hpd_c2 0)
  obtain ⟨M₁1, _, h11⟩ := exists_boundedC2Ambient (hpd_c2 1)
  obtain ⟨M₁2, _, h12⟩ := exists_boundedC2Ambient (hpd_c2 2)
  obtain ⟨M₁3, _, h13⟩ := exists_boundedC2Ambient (hpd_c2 3)
  let M : ℝ := M₀ + M₁0 + M₁1 + M₁2 + M₁3
  have h0_nn := hM₀.nonneg
  have h10_nn := h10.nonneg
  have h11_nn := h11.nonneg
  have h12_nn := h12.nonneg
  have h13_nn := h13.nonneg
  refine ⟨M, by dsimp [M]; linarith, hM₀.mono (by dsimp [M]; linarith), fun μ => ?_⟩
  fin_cases μ
  · exact h10.mono (by dsimp [M]; linarith)
  · exact h11.mono (by dsimp [M]; linarith)
  · exact h12.mono (by dsimp [M]; linarith)
  · exact h13.mono (by dsimp [M]; linarith)

theorem boundedC2Ambient_sin_eps_angle {M_Φ : ℝ} (hM_ge : 1 ≤ M_Φ)
    (hΦ : BoundedC2Ambient fgVShiftCartesianAngle M_Φ)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    BoundedC2Ambient (fun x => Real.sin (ε * fgVShiftCartesianAngle x))
      (2 * M_Φ ^ 2 * |ε|) := by
  let Φ := fgVShiftCartesianAngle
  have hM_nn : 0 ≤ M_Φ := by linarith
  have hM_le_sq : M_Φ ≤ M_Φ ^ 2 := by nlinarith
  have hM_le_2sq : M_Φ ≤ 2 * M_Φ ^ 2 := by nlinarith
  have hM_add_sq : M_Φ ^ 2 + M_Φ ≤ 2 * M_Φ ^ 2 := by nlinarith
  have hc2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 (fun y => Real.sin (ε * Φ y)) z :=
    fun z hz => Real.contDiff_sin.contDiffAt.comp z
      (contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle 2 hz))
  refine ⟨hc2, fun x hx => ?_⟩
  have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hΦ.2 x hx with ⟨h0, h1, h2⟩
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · calc |Real.sin (ε * Φ x)| ≤ |ε * Φ x| := Real.abs_sin_le_abs
      _ = |ε| * |Φ x| := abs_mul _ _
      _ ≤ |ε| * M_Φ := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_le_2sq (abs_nonneg _)
      _ = 2 * M_Φ ^ 2 * |ε| := by ring
  · rw [partialDeriv_sin_comp ε (hΦ.differentiableAt hx_sp) κ]
    have hc : |Real.cos (ε * Φ x)| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_mul, abs_mul]
    calc |ε| * |Real.cos (ε * Φ x)| * |partialDeriv Φ κ x|
        ≤ (|ε| * 1) * M_Φ := mul_le_mul
          (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (h1 κ)
          (abs_nonneg _) (by positivity)
      _ = |ε| * M_Φ := by ring
      _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_le_2sq (abs_nonneg _)
      _ = 2 * M_Φ ^ 2 * |ε| := by ring
  · have hev : (fun y => partialDeriv (fun w => Real.sin (ε * Φ w)) κ y) =ᶠ[𝓝 x]
        fun y => (ε * Real.cos (ε * Φ y)) * partialDeriv Φ κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact partialDeriv_sin_comp ε (hΦ.differentiableAt hy) κ
    rw [partialDeriv, hev.fderiv_eq]
    change |partialDeriv (fun y => (ε * Real.cos (ε * Φ y)) * partialDeriv Φ κ y) τ x| ≤ _
    have hcos_d : DifferentiableAt ℝ (fun y => Real.cos (ε * Φ y)) x :=
      (Real.contDiff_cos.contDiffAt.comp x
        (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
    rw [partialDeriv_mul ((differentiableAt_const ε).fun_mul hcos_d)
        (hΦ.differentiableAt_pd hx_sp κ) τ,
      partialDeriv_mul (differentiableAt_const ε) hcos_d τ,
      partialDeriv_const, zero_mul, zero_add,
      partialDeriv_cos_comp ε (hΦ.differentiableAt hx_sp) τ]
    have p1 : |ε * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ τ x) * partialDeriv Φ κ x| ≤
        |ε| * M_Φ ^ 2 := by
      have hs : |Real.sin (ε * Φ x)| ≤ 1 := Real.abs_sin_le_one _
      have hrew : |ε * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ τ x) * partialDeriv Φ κ x| =
          (|ε| * |ε|) * |Real.sin (ε * Φ x)| * |partialDeriv Φ τ x| * |partialDeriv Φ κ x| := by
        simp only [abs_mul, abs_neg]; ring
      rw [hrew]
      have he2 : |ε| * |ε| ≤ |ε| := by nlinarith [abs_nonneg ε]
      have m1 : (|ε| * |ε|) * |Real.sin (ε * Φ x)| ≤ |ε| * 1 :=
        mul_le_mul he2 hs (abs_nonneg _) (abs_nonneg _)
      have m2 : (|ε| * |ε|) * |Real.sin (ε * Φ x)| * |partialDeriv Φ τ x| ≤ |ε| * M_Φ := by
        calc (|ε| * |ε|) * |Real.sin (ε * Φ x)| * |partialDeriv Φ τ x|
            ≤ (|ε| * 1) * M_Φ := mul_le_mul m1 (h1 τ) (abs_nonneg _) (by positivity)
          _ = |ε| * M_Φ := by ring
      calc (|ε| * |ε|) * |Real.sin (ε * Φ x)| * |partialDeriv Φ τ x| * |partialDeriv Φ κ x|
          ≤ (|ε| * M_Φ) * M_Φ := mul_le_mul m2 (h1 κ) (abs_nonneg _) (by positivity)
        _ = |ε| * M_Φ ^ 2 := by ring
    have p2 : |(ε * Real.cos (ε * Φ x)) * partialDeriv (fun y => partialDeriv Φ κ y) τ x| ≤
        |ε| * M_Φ := by
      have hc : |Real.cos (ε * Φ x)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_mul, abs_mul]
      calc |ε| * |Real.cos (ε * Φ x)| * |partialDeriv (fun y => partialDeriv Φ κ y) τ x|
          ≤ (|ε| * 1) * M_Φ := mul_le_mul
            (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (h2 κ τ)
            (abs_nonneg _) (by positivity)
        _ = |ε| * M_Φ := by ring
    have htri := abs_add_le
      (ε * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ τ x) * partialDeriv Φ κ x)
      ((ε * Real.cos (ε * Φ x)) * partialDeriv (fun y => partialDeriv Φ κ y) τ x)
    have hsum_le : |ε| * M_Φ ^ 2 + |ε| * M_Φ ≤ 2 * M_Φ ^ 2 * |ε| := by
      calc |ε| * M_Φ ^ 2 + |ε| * M_Φ = |ε| * (M_Φ ^ 2 + M_Φ) := by ring
        _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_add_sq (abs_nonneg _)
        _ = 2 * M_Φ ^ 2 * |ε| := by ring
    dsimp only [Φ] at p1 p2 htri ⊢
    linarith

theorem boundedC2Ambient_cos_sub_one_eps_angle_abs {M_Φ : ℝ} (hM_ge : 1 ≤ M_Φ)
    (hΦ : BoundedC2Ambient fgVShiftCartesianAngle M_Φ)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    BoundedC2Ambient (fun x => Real.cos (ε * fgVShiftCartesianAngle x) - 1)
      (2 * M_Φ ^ 2 * |ε|) := by
  let Φ := fgVShiftCartesianAngle
  have hM_nn : 0 ≤ M_Φ := by linarith
  have hM_le_2sq : M_Φ ≤ 2 * M_Φ ^ 2 := by nlinarith
  have hM_add_sq : M_Φ ^ 2 + M_Φ ≤ 2 * M_Φ ^ 2 := by nlinarith
  have hc2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 (fun y => Real.cos (ε * Φ y) - 1) z :=
    fun z hz => (Real.contDiff_cos.contDiffAt.comp z
      (contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle 2 hz))).sub contDiffAt_const
  refine ⟨hc2, fun x hx => ?_⟩
  have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  rcases hΦ.2 x hx with ⟨h0, h1, h2⟩
  have hpd1 : ∀ {y : Spacetime4}, y ∈ SpatialNonzero → ∀ κ : Fin 4,
      partialDeriv (fun w => Real.cos (ε * Φ w) - 1) κ y =
        -(ε * Real.sin (ε * Φ y)) * partialDeriv Φ κ y := by
    intro y hy κ
    have hcos_d : DifferentiableAt ℝ (fun w => Real.cos (ε * Φ w)) y :=
      (Real.contDiff_cos.contDiffAt.comp y
        (contDiffAt_const.mul (hΦ.1 y hy))).differentiableAt (by norm_num)
    rw [partialDeriv_sub hcos_d (differentiableAt_const 1) κ,
      partialDeriv_const, sub_zero, partialDeriv_cos_comp ε (hΦ.differentiableAt hy) κ]
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · calc |Real.cos (ε * Φ x) - 1| ≤ |ε * Φ x| := abs_cos_sub_one_le_abs _
      _ = |ε| * |Φ x| := abs_mul _ _
      _ ≤ |ε| * M_Φ := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_le_2sq (abs_nonneg _)
      _ = 2 * M_Φ ^ 2 * |ε| := by ring
  · rw [hpd1 hx_sp κ]
    have hs : |Real.sin (ε * Φ x)| ≤ 1 := Real.abs_sin_le_one _
    simp only [abs_mul, abs_neg]
    calc |ε| * |Real.sin (ε * Φ x)| * |partialDeriv Φ κ x|
        ≤ (|ε| * 1) * M_Φ := mul_le_mul
          (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (h1 κ)
          (abs_nonneg _) (by positivity)
      _ = |ε| * M_Φ := by ring
      _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_le_2sq (abs_nonneg _)
      _ = 2 * M_Φ ^ 2 * |ε| := by ring
  · have hev : (fun y => partialDeriv (fun w => Real.cos (ε * Φ w) - 1) κ y) =ᶠ[𝓝 x]
        fun y => ((-ε) * Real.sin (ε * Φ y)) * partialDeriv Φ κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      rw [hpd1 hy κ]; ring
    rw [partialDeriv, hev.fderiv_eq]
    change |partialDeriv (fun y => ((-ε) * Real.sin (ε * Φ y)) * partialDeriv Φ κ y) τ x| ≤ _
    have hsin_d : DifferentiableAt ℝ (fun y => Real.sin (ε * Φ y)) x :=
      (Real.contDiff_sin.contDiffAt.comp x
        (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
    rw [partialDeriv_mul ((differentiableAt_const (-ε)).fun_mul hsin_d)
        (hΦ.differentiableAt_pd hx_sp κ) τ,
      partialDeriv_mul (differentiableAt_const (-ε)) hsin_d τ,
      partialDeriv_const, zero_mul, zero_add,
      partialDeriv_sin_comp ε (hΦ.differentiableAt hx_sp) τ]
    have p1 : |(-ε) * (ε * Real.cos (ε * Φ x) * partialDeriv Φ τ x) * partialDeriv Φ κ x| ≤
        |ε| * M_Φ ^ 2 := by
      have hc : |Real.cos (ε * Φ x)| ≤ 1 := Real.abs_cos_le_one _
      have hrew : |(-ε) * (ε * Real.cos (ε * Φ x) * partialDeriv Φ τ x) * partialDeriv Φ κ x| =
          (|ε| * |ε|) * |Real.cos (ε * Φ x)| * |partialDeriv Φ τ x| * |partialDeriv Φ κ x| := by
        simp only [abs_mul, abs_neg]; ring
      rw [hrew]
      have he2 : |ε| * |ε| ≤ |ε| := by nlinarith [abs_nonneg ε]
      have m1 : (|ε| * |ε|) * |Real.cos (ε * Φ x)| ≤ |ε| * 1 :=
        mul_le_mul he2 hc (abs_nonneg _) (abs_nonneg _)
      have m2 : (|ε| * |ε|) * |Real.cos (ε * Φ x)| * |partialDeriv Φ τ x| ≤ |ε| * M_Φ := by
        calc (|ε| * |ε|) * |Real.cos (ε * Φ x)| * |partialDeriv Φ τ x|
            ≤ (|ε| * 1) * M_Φ := mul_le_mul m1 (h1 τ) (abs_nonneg _) (by positivity)
          _ = |ε| * M_Φ := by ring
      calc (|ε| * |ε|) * |Real.cos (ε * Φ x)| * |partialDeriv Φ τ x| * |partialDeriv Φ κ x|
          ≤ (|ε| * M_Φ) * M_Φ := mul_le_mul m2 (h1 κ) (abs_nonneg _) (by positivity)
        _ = |ε| * M_Φ ^ 2 := by ring
    have p2 : |((-ε) * Real.sin (ε * Φ x)) * partialDeriv (fun y => partialDeriv Φ κ y) τ x| ≤
        |ε| * M_Φ := by
      have hs : |Real.sin (ε * Φ x)| ≤ 1 := Real.abs_sin_le_one _
      simp only [abs_mul, abs_neg]
      calc |ε| * |Real.sin (ε * Φ x)| * |partialDeriv (fun y => partialDeriv Φ κ y) τ x|
          ≤ (|ε| * 1) * M_Φ := mul_le_mul
            (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (h2 κ τ)
            (abs_nonneg _) (by positivity)
        _ = |ε| * M_Φ := by ring
    have htri := abs_add_le
      ((-ε) * (ε * Real.cos (ε * Φ x) * partialDeriv Φ τ x) * partialDeriv Φ κ x)
      (((-ε) * Real.sin (ε * Φ x)) * partialDeriv (fun y => partialDeriv Φ κ y) τ x)
    have hsum_le : |ε| * M_Φ ^ 2 + |ε| * M_Φ ≤ 2 * M_Φ ^ 2 * |ε| := by
      calc |ε| * M_Φ ^ 2 + |ε| * M_Φ = |ε| * (M_Φ ^ 2 + M_Φ) := by ring
        _ ≤ |ε| * (2 * M_Φ ^ 2) := mul_le_mul_of_nonneg_left hM_add_sq (abs_nonneg _)
        _ = 2 * M_Φ ^ 2 * |ε| := by ring
    dsimp only [Φ] at p1 p2 htri ⊢
    linarith

theorem boundedC2Ambient_cos_sub_one_eps_angle_sq {M_Φ : ℝ} (hM_ge : 1 ≤ M_Φ)
    (hΦ : BoundedC2Ambient fgVShiftCartesianAngle M_Φ)
    (hdΦ : ∀ μ : Fin 4, BoundedC2Ambient (fun x => partialDeriv fgVShiftCartesianAngle μ x) M_Φ)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    BoundedC2Ambient (fun x => Real.cos (ε * fgVShiftCartesianAngle x) - 1)
      (8 * M_Φ ^ 3 * ε ^ 2) := by
  let Φ := fgVShiftCartesianAngle
  have hM2_le : M_Φ ^ 2 ≤ 8 * M_Φ ^ 3 := by nlinarith [sq_nonneg M_Φ]
  have hS1 : BoundedC2Ambient (fun x => ε * Real.sin (ε * Φ x)) (2 * M_Φ ^ 2 * ε ^ 2) := by
    have h := (boundedC2Ambient_sin_eps_angle hM_ge hΦ hε).const_mul ε
    have hrew : |ε| * (2 * M_Φ ^ 2 * |ε|) = 2 * M_Φ ^ 2 * ε ^ 2 := by
      have : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
      linear_combination (2 * M_Φ ^ 2) * this
    rwa [hrew] at h
  have hprod : ∀ κ : Fin 4,
      BoundedC2Ambient (fun y => -(ε * Real.sin (ε * Φ y) * partialDeriv Φ κ y))
        (8 * M_Φ ^ 3 * ε ^ 2) := by
    intro κ
    have hm := (hS1.mul (hdΦ κ)).neg
    exact hm.mono (by linarith)
  have hc2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 (fun y => Real.cos (ε * Φ y) - 1) z :=
    fun z hz => (Real.contDiff_cos.contDiffAt.comp z
      (contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle 2 hz))).sub contDiffAt_const
  have hpd1 : ∀ {y : Spacetime4}, y ∈ SpatialNonzero → ∀ κ : Fin 4,
      partialDeriv (fun w => Real.cos (ε * Φ w) - 1) κ y =
        -(ε * Real.sin (ε * Φ y) * partialDeriv Φ κ y) := by
    intro y hy κ
    have hcos_d : DifferentiableAt ℝ (fun w => Real.cos (ε * Φ w)) y :=
      (Real.contDiff_cos.contDiffAt.comp y
        (contDiffAt_const.mul (hΦ.1 y hy))).differentiableAt (by norm_num)
    rw [partialDeriv_sub hcos_d (differentiableAt_const 1) κ,
      partialDeriv_const, sub_zero, partialDeriv_cos_comp ε (hΦ.differentiableAt hy) κ]
    ring
  refine ⟨hc2, fun x hx => ?_⟩
  have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · have h0 := (hΦ.2 x hx).1
    have hsq : (Φ x) ^ 2 ≤ M_Φ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : 0 ≤ M_Φ)])
    calc |Real.cos (ε * Φ x) - 1| ≤ (ε * Φ x) ^ 2 := abs_cos_sub_one_le_sq _
      _ = Φ x ^ 2 * ε ^ 2 := by ring
      _ ≤ M_Φ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
      _ ≤ (8 * M_Φ ^ 3) * ε ^ 2 := mul_le_mul_of_nonneg_right hM2_le (sq_nonneg ε)
  · rw [hpd1 hx_sp κ]
    exact ((hprod κ).2 x hx).1
  · have hev : (fun y => partialDeriv (fun w => Real.cos (ε * Φ w) - 1) κ y) =ᶠ[𝓝 x]
        fun y => -(ε * Real.sin (ε * Φ y) * partialDeriv Φ κ y) := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact hpd1 hy κ
    rw [partialDeriv, hev.fderiv_eq]
    exact ((hprod κ).2 x hx).2.1 τ

theorem boundedC2Ambient_sin_sub_self_eps_angle_sq {M_Φ : ℝ} (hM_ge : 1 ≤ M_Φ)
    (hΦ : BoundedC2Ambient fgVShiftCartesianAngle M_Φ)
    (hdΦ : ∀ μ : Fin 4, BoundedC2Ambient (fun x => partialDeriv fgVShiftCartesianAngle μ x) M_Φ)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    BoundedC2Ambient (fun x => Real.sin (ε * fgVShiftCartesianAngle x) -
        ε * fgVShiftCartesianAngle x)
      (8 * M_Φ ^ 3 * ε ^ 2) := by
  let Φ := fgVShiftCartesianAngle
  have hM2_le : M_Φ ^ 2 ≤ 8 * M_Φ ^ 3 := by nlinarith [sq_nonneg M_Φ]
  have hC1 : BoundedC2Ambient (fun x => ε * (Real.cos (ε * Φ x) - 1)) (2 * M_Φ ^ 2 * ε ^ 2) := by
    have h := (boundedC2Ambient_cos_sub_one_eps_angle_abs hM_ge hΦ hε).const_mul ε
    have hrew : |ε| * (2 * M_Φ ^ 2 * |ε|) = 2 * M_Φ ^ 2 * ε ^ 2 := by
      have : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
      linear_combination (2 * M_Φ ^ 2) * this
    rwa [hrew] at h
  have hprod : ∀ κ : Fin 4,
      BoundedC2Ambient (fun y => (ε * (Real.cos (ε * Φ y) - 1)) * partialDeriv Φ κ y)
        (8 * M_Φ ^ 3 * ε ^ 2) := by
    intro κ
    exact (hC1.mul (hdΦ κ)).mono (by linarith)
  have hc2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 (fun y => Real.sin (ε * Φ y) - ε * Φ y) z :=
    fun z hz => (Real.contDiff_sin.contDiffAt.comp z
      (contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle 2 hz))).sub
      (contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle 2 hz))
  have hpd1 : ∀ {y : Spacetime4}, y ∈ SpatialNonzero → ∀ κ : Fin 4,
      partialDeriv (fun w => Real.sin (ε * Φ w) - ε * Φ w) κ y =
        (ε * (Real.cos (ε * Φ y) - 1)) * partialDeriv Φ κ y := by
    intro y hy κ
    have hsin_d : DifferentiableAt ℝ (fun w => Real.sin (ε * Φ w)) y :=
      (Real.contDiff_sin.contDiffAt.comp y
        (contDiffAt_const.mul (hΦ.1 y hy))).differentiableAt (by norm_num)
    have hlin_d : DifferentiableAt ℝ (fun w => ε * Φ w) y :=
      (differentiableAt_const ε).fun_mul (hΦ.differentiableAt hy)
    rw [partialDeriv_sub hsin_d hlin_d κ,
      partialDeriv_sin_comp ε (hΦ.differentiableAt hy) κ,
      partialDeriv_mul (differentiableAt_const ε) (hΦ.differentiableAt hy) κ,
      partialDeriv_const, zero_mul, zero_add]
    ring
  refine ⟨hc2, fun x hx => ?_⟩
  have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · have h0 := (hΦ.2 x hx).1
    have hsq : (Φ x) ^ 2 ≤ M_Φ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : 0 ≤ M_Φ)])
    calc |Real.sin (ε * Φ x) - ε * Φ x| ≤ (ε * Φ x) ^ 2 := abs_sin_sub_self_le_sq _
      _ = Φ x ^ 2 * ε ^ 2 := by ring
      _ ≤ M_Φ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
      _ ≤ (8 * M_Φ ^ 3) * ε ^ 2 := mul_le_mul_of_nonneg_right hM2_le (sq_nonneg ε)
  · rw [hpd1 hx_sp κ]
    exact ((hprod κ).2 x hx).1
  · have hev : (fun y => partialDeriv (fun w => Real.sin (ε * Φ w) - ε * Φ w) κ y) =ᶠ[𝓝 x]
        fun y => (ε * (Real.cos (ε * Φ y) - 1)) * partialDeriv Φ κ y := by
      filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
      exact hpd1 hy κ
    rw [partialDeriv, hev.fderiv_eq]
    exact ((hprod κ).2 x hx).2.1 τ

theorem boundedC2Ambient_coord (i : Fin 4) :
    BoundedC2Ambient (fun x : Spacetime4 => x i) 1 := by
  have hc2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 (fun y : Spacetime4 => y i) z :=
    fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt
  refine ⟨hc2, fun x hx => ⟨?_, fun κ => ?_, fun κ τ => ?_⟩⟩
  · have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hx.1
    fin_cases i <;> dsimp
    · exact hx.2
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · rw [partialDeriv_coord]
    split_ifs <;> norm_num
  · have h1 : (fun y : Spacetime4 => partialDeriv (fun w : Spacetime4 => w i) κ y) =
        fun _ => if κ = i then 1 else 0 := by
      funext y; exact partialDeriv_coord i κ y
    rw [h1, partialDeriv_const, abs_zero]
    norm_num

theorem exists_jacobianMat_azimuthalShiftMap_c2_approx :
    ∃ C_J : ℝ, 1 ≤ C_J ∧
      ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ α μ : Fin 4,
        BoundedC2Ambient (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ) C_J ∧
        BoundedC2Ambient
          (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0))
          (C_J * |ε|) ∧
        BoundedC2Ambient
          (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ -
            ((if μ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α μ))
          (C_J * ε ^ 2) := by
  obtain ⟨M_Φ, hM_ge, hΦ, hdΦ⟩ := exists_fgVShift_c3_bound
  have hJX_c2 : ∀ α μ : Fin 4, ∀ z ∈ SpatialNonzero,
      ContDiffAt ℝ 2 (fun y => jacobianMat fgVDNGaugeVec y α μ) z := by
    intro α μ z hz
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
    exact L.contDiff.contDiffAt.comp z
      ((contDiffAt_fgVDNGaugeVec_coord 3 α hz).fderiv_right (m := 2) (by norm_num))
  have hJX_all : ∃ M_JX : ℝ, 1 ≤ M_JX ∧
      ∀ α μ : Fin 4, BoundedC2Ambient (fun x => jacobianMat fgVDNGaugeVec x α μ) M_JX := by
    choose Mf hMf_ge hMf using fun p : Fin 4 × Fin 4 => exists_boundedC2Ambient (hJX_c2 p.1 p.2)
    let Mtot : ℝ := 1 + ∑ p : Fin 4 × Fin 4, Mf p
    have hsum_nn : 0 ≤ ∑ p : Fin 4 × Fin 4, Mf p :=
      Finset.sum_nonneg fun p _ => (hMf p).nonneg
    refine ⟨Mtot, by dsimp [Mtot]; linarith, fun α μ => ?_⟩
    have hle : Mf (α, μ) ≤ ∑ p : Fin 4 × Fin 4, Mf p :=
      Finset.single_le_sum (f := Mf) (fun p _ => (hMf p).nonneg) (Finset.mem_univ (α, μ))
    exact (hMf (α, μ)).mono (by dsimp [Mtot]; linarith)
  obtain ⟨M_JX, hMJX_ge, hJX⟩ := hJX_all
  let B_rem : ℝ := 128 * M_Φ ^ 3
  let C_J : ℝ := 1 + M_JX + B_rem
  have hBrem_pos : 0 ≤ B_rem := by dsimp [B_rem]; positivity
  have hCJ_ge : 1 ≤ C_J := by dsimp [C_J]; linarith
  refine ⟨C_J, hCJ_ge, fun ε hε_mem α μ => ?_⟩
  have hε : |ε| ≤ 1 := abs_le.mpr hε_mem
  have hrem : BoundedC2Ambient
      (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ -
        ((if μ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α μ))
      (B_rem * ε ^ 2) := by
    let Φ := fgVShiftCartesianAngle
    have hC2 := boundedC2Ambient_cos_sub_one_eps_angle_sq hM_ge hΦ hdΦ hε
    have hS2 := boundedC2Ambient_sin_sub_self_eps_angle_sq hM_ge hΦ hdΦ hε
    have hx1 := boundedC2Ambient_coord 1
    have hx2 := boundedC2Ambient_coord 2
    let ΔΨ1 : Spacetime4 → ℝ := fun y =>
      y 1 * (Real.cos (ε * Φ y) - 1) + y 2 * (Real.sin (ε * Φ y) - ε * Φ y)
    let ΔΨ2 : Spacetime4 → ℝ := fun y =>
      (-y 1) * (Real.sin (ε * Φ y) - ε * Φ y) + y 2 * (Real.cos (ε * Φ y) - 1)
    have hS1 : BoundedC2Ambient (fun x => ε * Real.sin (ε * Φ x)) (2 * M_Φ ^ 2 * ε ^ 2) := by
      have h := (boundedC2Ambient_sin_eps_angle hM_ge hΦ hε).const_mul ε
      have hrew : |ε| * (2 * M_Φ ^ 2 * |ε|) = 2 * M_Φ ^ 2 * ε ^ 2 := by
        have : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
        linear_combination (2 * M_Φ ^ 2) * this
      rwa [hrew] at h
    have hC1 : BoundedC2Ambient (fun x => ε * (Real.cos (ε * Φ x) - 1)) (2 * M_Φ ^ 2 * ε ^ 2) := by
      have h := (boundedC2Ambient_cos_sub_one_eps_angle_abs hM_ge hΦ hε).const_mul ε
      have hrew : |ε| * (2 * M_Φ ^ 2 * |ε|) = 2 * M_Φ ^ 2 * ε ^ 2 := by
        have : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
        linear_combination (2 * M_Φ ^ 2) * this
      rwa [hrew] at h
    fin_cases α <;> dsimp
    · have hzero : (fun x => jacobianMat (azimuthalShiftMap (-ε)) x 0 μ -
          ((if μ = 0 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 0 μ)) = fun _ => 0 := by
        funext x
        simp [jacobianMat, azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec,
          partialDeriv_coord, partialDeriv_const]
      rw [hzero]
      exact (BoundedC2Ambient.const 0).mono (by rw [abs_zero]; positivity)
    · have hid1 : ∀ y : Spacetime4,
          azimuthalShiftMap (-ε) y 1 - (y 1 - ε * fgVDNGaugeVec y 1) = ΔΨ1 y := by
        intro y
        dsimp [azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec, ΔΨ1, Φ]
        have hneg : -ε * fgVShiftCartesianAngle y = -(ε * fgVShiftCartesianAngle y) := by ring
        rw [hneg, Real.cos_neg, Real.sin_neg]
        ring
      have hpd_eq : ∀ x ∈ SpatialNonzero,
          jacobianMat (azimuthalShiftMap (-ε)) x 1 μ -
            ((if μ = 1 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 1 μ) =
          (if μ = 1 then 1 else 0) * (Real.cos (ε * Φ x) - 1) +
            x 1 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x) +
            (if μ = 2 then 1 else 0) * (Real.sin (ε * Φ x) - ε * Φ x) +
            x 2 * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x) := by
        intro x hx_sp
        have hΨ_d : DifferentiableAt ℝ (fun y => azimuthalShiftMap (-ε) y 1) x :=
          (contDiffAt_azimuthalShiftMap_coord (-ε) 1 1 hx_sp).differentiableAt one_ne_zero
        have hy1_d : DifferentiableAt ℝ (fun y : Spacetime4 => y 1) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
        have hy2_d : DifferentiableAt ℝ (fun y : Spacetime4 => y 2) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).differentiableAt
        have hX_d : DifferentiableAt ℝ (fun y => fgVDNGaugeVec y 1) x :=
          (contDiffAt_fgVDNGaugeVec_coord 1 1 hx_sp).differentiableAt one_ne_zero
        have hlhs : partialDeriv (fun y =>
            azimuthalShiftMap (-ε) y 1 - (y 1 - ε * fgVDNGaugeVec y 1)) μ x =
            jacobianMat (azimuthalShiftMap (-ε)) x 1 μ -
              ((if μ = 1 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 1 μ) := by
          rw [partialDeriv_sub hΨ_d (hy1_d.fun_sub ((differentiableAt_const ε).fun_mul hX_d)) μ,
            partialDeriv_sub hy1_d ((differentiableAt_const ε).fun_mul hX_d) μ,
            partialDeriv_mul (differentiableAt_const ε) hX_d μ,
            partialDeriv_const, zero_mul, zero_add, partialDeriv_coord]
          rfl
        have hrhs : partialDeriv ΔΨ1 μ x =
            (if μ = 1 then 1 else 0) * (Real.cos (ε * Φ x) - 1) +
              x 1 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x) +
              (if μ = 2 then 1 else 0) * (Real.sin (ε * Φ x) - ε * Φ x) +
              x 2 * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x) := by
          dsimp [ΔΨ1]
          have hc_d : DifferentiableAt ℝ (fun y => Real.cos (ε * Φ y) - 1) x :=
            (hC2.differentiableAt hx_sp)
          have hs_d : DifferentiableAt ℝ (fun y => Real.sin (ε * Φ y) - ε * Φ y) x :=
            (hS2.differentiableAt hx_sp)
          have hcos_raw : DifferentiableAt ℝ (fun y => Real.cos (ε * Φ y)) x :=
            (Real.contDiff_cos.contDiffAt.comp x
              (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
          have hsin_raw : DifferentiableAt ℝ (fun y => Real.sin (ε * Φ y)) x :=
            (Real.contDiff_sin.contDiffAt.comp x
              (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
          rw [partialDeriv_add (hy1_d.fun_mul hc_d) (hy2_d.fun_mul hs_d) μ,
            partialDeriv_mul hy1_d hc_d μ, partialDeriv_mul hy2_d hs_d μ,
            partialDeriv_coord, partialDeriv_coord,
            partialDeriv_sub hcos_raw (differentiableAt_const 1) μ,
            partialDeriv_sub hsin_raw ((differentiableAt_const ε).fun_mul (hΦ.differentiableAt hx_sp)) μ,
            partialDeriv_mul (differentiableAt_const ε) (hΦ.differentiableAt hx_sp) μ,
            partialDeriv_const, partialDeriv_const,
            partialDeriv_cos_comp ε (hΦ.differentiableAt hx_sp) μ,
            partialDeriv_sin_comp ε (hΦ.differentiableAt hx_sp) μ]
          ring
        have hfeq : (fun y => azimuthalShiftMap (-ε) y 1 - (y 1 - ε * fgVDNGaugeVec y 1)) = ΔΨ1 :=
          funext hid1
        rw [← hlhs, hfeq, hrhs]
      let R1 : Spacetime4 → ℝ := fun x =>
        ((if μ = 1 then (1 : ℝ) else 0) * (Real.cos (ε * Φ x) - 1) +
          x 1 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x)) +
          ((if μ = 2 then (1 : ℝ) else 0) * (Real.sin (ε * Φ x) - ε * Φ x) +
            x 2 * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x))
      have hR1 : BoundedC2Ambient R1 (B_rem * ε ^ 2) := by
        have hc_if1 : |(if μ = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hc_if2 : |(if μ = 2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h8_nn : 0 ≤ 8 * M_Φ ^ 3 * ε ^ 2 := by positivity
        have b1 := (hC2.const_mul (if μ = 1 then (1 : ℝ) else 0)).mono
          (by simpa using mul_le_mul_of_nonneg_right hc_if1 h8_nn)
        have b2 := hx1.mul (hS1.neg.mul (hdΦ μ))
        have b3 := (hS2.const_mul (if μ = 2 then (1 : ℝ) else 0)).mono
          (by simpa using mul_le_mul_of_nonneg_right hc_if2 h8_nn)
        have b4 := hx2.mul (hC1.mul (hdΦ μ))
        exact ((b1.add b2).add (b3.add b4)).mono
          (by dsimp [B_rem]; linarith [h8_nn])
      exact hR1.congr_spatialNonzero fun w hw => by dsimp [R1]; rw [hpd_eq w hw]; ring
    · have hid2 : ∀ y : Spacetime4,
          azimuthalShiftMap (-ε) y 2 - (y 2 - ε * fgVDNGaugeVec y 2) = ΔΨ2 y := by
        intro y
        dsimp [azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec, ΔΨ2, Φ]
        have hneg : -ε * fgVShiftCartesianAngle y = -(ε * fgVShiftCartesianAngle y) := by ring
        rw [hneg, Real.cos_neg, Real.sin_neg]
        ring
      have hpd_eq : ∀ x ∈ SpatialNonzero,
          jacobianMat (azimuthalShiftMap (-ε)) x 2 μ -
            ((if μ = 2 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 2 μ) =
          (-(if μ = 1 then (1 : ℝ) else 0)) * (Real.sin (ε * Φ x) - ε * Φ x) +
            (-x 1) * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x) +
            (if μ = 2 then (1 : ℝ) else 0) * (Real.cos (ε * Φ x) - 1) +
            x 2 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x) := by
        intro x hx_sp
        have hΨ_d : DifferentiableAt ℝ (fun y => azimuthalShiftMap (-ε) y 2) x :=
          (contDiffAt_azimuthalShiftMap_coord (-ε) 1 2 hx_sp).differentiableAt one_ne_zero
        have hy1_d : DifferentiableAt ℝ (fun y : Spacetime4 => y 1) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
        have hy2_d : DifferentiableAt ℝ (fun y : Spacetime4 => y 2) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).differentiableAt
        have hX_d : DifferentiableAt ℝ (fun y => fgVDNGaugeVec y 2) x :=
          (contDiffAt_fgVDNGaugeVec_coord 1 2 hx_sp).differentiableAt one_ne_zero
        have hlhs : partialDeriv (fun y =>
            azimuthalShiftMap (-ε) y 2 - (y 2 - ε * fgVDNGaugeVec y 2)) μ x =
            jacobianMat (azimuthalShiftMap (-ε)) x 2 μ -
              ((if μ = 2 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 2 μ) := by
          rw [partialDeriv_sub hΨ_d (hy2_d.fun_sub ((differentiableAt_const ε).fun_mul hX_d)) μ,
            partialDeriv_sub hy2_d ((differentiableAt_const ε).fun_mul hX_d) μ,
            partialDeriv_mul (differentiableAt_const ε) hX_d μ,
            partialDeriv_const, zero_mul, zero_add, partialDeriv_coord]
          rfl
        have hrhs : partialDeriv ΔΨ2 μ x =
            (-(if μ = 1 then (1 : ℝ) else 0)) * (Real.sin (ε * Φ x) - ε * Φ x) +
              (-x 1) * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x) +
              (if μ = 2 then (1 : ℝ) else 0) * (Real.cos (ε * Φ x) - 1) +
              x 2 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x) := by
          dsimp [ΔΨ2]
          have hc_d : DifferentiableAt ℝ (fun y => Real.cos (ε * Φ y) - 1) x :=
            (hC2.differentiableAt hx_sp)
          have hs_d : DifferentiableAt ℝ (fun y => Real.sin (ε * Φ y) - ε * Φ y) x :=
            (hS2.differentiableAt hx_sp)
          have hcos_raw : DifferentiableAt ℝ (fun y => Real.cos (ε * Φ y)) x :=
            (Real.contDiff_cos.contDiffAt.comp x
              (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
          have hsin_raw : DifferentiableAt ℝ (fun y => Real.sin (ε * Φ y)) x :=
            (Real.contDiff_sin.contDiffAt.comp x
              (contDiffAt_const.mul (hΦ.1 x hx_sp))).differentiableAt (by norm_num)
          have hnegy1 : partialDeriv (fun y : Spacetime4 => -y 1) μ x =
              -(if μ = 1 then (1 : ℝ) else 0) := by
            have hrew : (fun y : Spacetime4 => -y 1) = fun y => (-1 : ℝ) * y 1 := by
              funext y; ring
            rw [hrew, partialDeriv_mul (differentiableAt_const (-1)) hy1_d μ,
              partialDeriv_const, zero_mul, zero_add, partialDeriv_coord]
            ring
          have hny1_d : DifferentiableAt ℝ (fun y : Spacetime4 => -y 1) x := hy1_d.neg
          rw [partialDeriv_add (hny1_d.fun_mul hs_d) (hy2_d.fun_mul hc_d) μ,
            partialDeriv_mul hny1_d hs_d μ, partialDeriv_mul hy2_d hc_d μ,
            hnegy1, partialDeriv_coord,
            partialDeriv_sub hcos_raw (differentiableAt_const 1) μ,
            partialDeriv_sub hsin_raw ((differentiableAt_const ε).fun_mul (hΦ.differentiableAt hx_sp)) μ,
            partialDeriv_mul (differentiableAt_const ε) (hΦ.differentiableAt hx_sp) μ,
            partialDeriv_const, partialDeriv_const,
            partialDeriv_cos_comp ε (hΦ.differentiableAt hx_sp) μ,
            partialDeriv_sin_comp ε (hΦ.differentiableAt hx_sp) μ]
          ring
        have hfeq : (fun y => azimuthalShiftMap (-ε) y 2 - (y 2 - ε * fgVDNGaugeVec y 2)) = ΔΨ2 :=
          funext hid2
        rw [← hlhs, hfeq, hrhs]
      let R2 : Spacetime4 → ℝ := fun x =>
        ((-(if μ = 1 then (1 : ℝ) else 0)) * (Real.sin (ε * Φ x) - ε * Φ x) +
          (-x 1) * ((ε * (Real.cos (ε * Φ x) - 1)) * partialDeriv Φ μ x)) +
          ((if μ = 2 then (1 : ℝ) else 0) * (Real.cos (ε * Φ x) - 1) +
            x 2 * (-(ε * Real.sin (ε * Φ x)) * partialDeriv Φ μ x))
      have hR2 : BoundedC2Ambient R2 (B_rem * ε ^ 2) := by
        have hc_if1 : |-(if μ = 1 then (1 : ℝ) else 0)| ≤ 1 := by
          rw [abs_neg]; split_ifs <;> norm_num
        have hc_if2 : |(if μ = 2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h8_nn : 0 ≤ 8 * M_Φ ^ 3 * ε ^ 2 := by positivity
        have b1 := (hS2.const_mul (-(if μ = 1 then (1 : ℝ) else 0))).mono
          (by simpa using mul_le_mul_of_nonneg_right hc_if1 h8_nn)
        have b2 := hx1.neg.mul (hC1.mul (hdΦ μ))
        have b3 := (hC2.const_mul (if μ = 2 then (1 : ℝ) else 0)).mono
          (by simpa using mul_le_mul_of_nonneg_right hc_if2 h8_nn)
        have b4 := hx2.mul (hS1.neg.mul (hdΦ μ))
        exact ((b1.add b2).add (b3.add b4)).mono
          (by dsimp [B_rem]; linarith [h8_nn])
      exact hR2.congr_spatialNonzero fun w hw => by dsimp [R2]; rw [hpd_eq w hw]; ring
    · have hzero : (fun x => jacobianMat (azimuthalShiftMap (-ε)) x 3 μ -
          ((if μ = 3 then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x 3 μ)) = fun _ => 0 := by
        funext x
        simp [jacobianMat, azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec,
          partialDeriv_coord, partialDeriv_const]
      rw [hzero]
      exact (BoundedC2Ambient.const 0).mono (by rw [abs_zero]; positivity)
  have hrem_CJ : BoundedC2Ambient
      (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ -
        ((if μ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α μ))
      (C_J * ε ^ 2) :=
    hrem.mono (by
      have : B_rem ≤ C_J := by dsimp [C_J]; linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg ε))
  have hdiff1 : BoundedC2Ambient
      (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0))
      (C_J * |ε|) := by
    have hrew : (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0)) =
        fun x => (-ε) * jacobianMat fgVDNGaugeVec x α μ +
          (jacobianMat (azimuthalShiftMap (-ε)) x α μ -
            ((if μ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α μ)) := by
      funext x; ring
    rw [hrew]
    have b1 := (hJX α μ).const_mul (-ε)
    rw [abs_neg] at b1
    have he2 : ε ^ 2 ≤ |ε| := by
      have : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
      nlinarith [abs_nonneg ε]
    have hb : |ε| * M_JX + B_rem * ε ^ 2 ≤ C_J * |ε| := by
      have h1 : B_rem * ε ^ 2 ≤ B_rem * |ε| := mul_le_mul_of_nonneg_left he2 hBrem_pos
      dsimp [C_J]
      nlinarith [abs_nonneg ε]
    exact (b1.add hrem).mono hb
  have hJ0 : BoundedC2Ambient
      (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ) C_J := by
    have hrew : (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ) =
        fun x => (if μ = α then (1 : ℝ) else 0) +
          (jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0)) := by
      funext x; ring
    rw [hrew]
    have bc : BoundedC2Ambient (fun _ => if μ = α then (1 : ℝ) else 0) 1 :=
      (BoundedC2Ambient.const _).mono (by split_ifs <;> norm_num)
    have hdiff_bound : BoundedC2Ambient
        (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0))
        (M_JX + B_rem) := by
      have hrew2 : (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0)) =
          fun x => (-ε) * jacobianMat fgVDNGaugeVec x α μ +
            (jacobianMat (azimuthalShiftMap (-ε)) x α μ -
              ((if μ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α μ)) := by
        funext x; ring
      rw [hrew2]
      have b1 := (hJX α μ).const_mul (-ε)
      rw [abs_neg] at b1
      have he_sq : ε ^ 2 ≤ 1 := by nlinarith [hε_mem.1, hε_mem.2]
      exact (b1.add hrem).mono (by
        have p1 : |ε| * M_JX ≤ 1 * M_JX :=
          mul_le_mul_of_nonneg_right hε (by linarith)
        have p2 : B_rem * ε ^ 2 ≤ B_rem * 1 :=
          mul_le_mul_of_nonneg_left he_sq hBrem_pos
        linarith)
    exact (bc.add hdiff_bound).mono (by dsimp [C_J]; linarith)
  exact ⟨hJ0, hdiff1, hrem_CJ⟩

theorem hasDerivAt_azimuthalShiftMap_orbit (x : Spacetime4) (s : ℝ) (σ : Fin 4) :
    HasDerivAt (fun t : ℝ => azimuthalShiftMap t x σ)
      (fgVDNGaugeVec (azimuthalShiftMap s x) σ) s := by
  let Φx := fgVShiftCartesianAngle x
  have hφ_inv : fgVShiftCartesianAngle (azimuthalShiftMap s x) = Φx :=
    fgVShiftCartesianAngle_azimuthalShiftMap s x
  have hlin : HasDerivAt (fun t : ℝ => t * Φx) Φx s := by
    simpa using (hasDerivAt_id s).mul_const Φx
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * Φx))
      (-Real.sin (s * Φx) * Φx) s := hlin.cos
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * Φx))
      (Real.cos (s * Φx) * Φx) s := hlin.sin
  fin_cases σ <;> dsimp
  · dsimp [azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec]
    simpa using hasDerivAt_const s (x 0)
  · dsimp [fgVDNGaugeVec, azimuthalKillingVec]
    rw [hφ_inv]
    have hd := (hcos.const_mul (x 1)).sub (hsin.const_mul (x 2))
    convert hd using 1
    dsimp [azimuthalShiftMap, Φx]; ring
  · dsimp [fgVDNGaugeVec, azimuthalKillingVec]
    rw [hφ_inv]
    have hd := (hsin.const_mul (x 1)).add (hcos.const_mul (x 2))
    convert hd using 1
    dsimp [azimuthalShiftMap, Φx]; ring
  · dsimp [azimuthalShiftMap, fgVDNGaugeVec, azimuthalKillingVec]
    simpa using hasDerivAt_const s (x 3)

theorem exists_azimuthalShiftMap_orbit_lip {H : Spacetime4 → ℝ}
    (hH : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 1 H z) :
    ∃ M_H : ℝ, 1 ≤ M_H ∧
      ∀ (ε : ℝ) (x : Spacetime4), x ∈ UnitRadiusDoubleConeSlice →
        |H (azimuthalShiftMap (-ε) x) - H x| ≤ M_H * |ε| := by
  let DH : Spacetime4 → ℝ := fun z =>
    ∑ σ : Fin 4, fgVDNGaugeVec z σ * partialDeriv H σ z
  have hDH_cont : ContinuousOn DH UnitRadiusDoubleConeSlice := by
    refine continuousOn_finsetSum Finset.univ fun σ _ => ?_
    have hX_c : ContinuousOn (fun z => fgVDNGaugeVec z σ) UnitRadiusDoubleConeSlice :=
      fun z hz => (contDiffAt_fgVDNGaugeVec_coord 1 σ
        (unitRadiusDoubleConeSlice_subset_spatialNonzero hz)).continuousAt.continuousWithinAt
    have hpd_c : ContinuousOn (fun z => partialDeriv H σ z) UnitRadiusDoubleConeSlice := by
      intro z hz
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
      have hc0 : ContDiffAt ℝ 0 (fun y => partialDeriv H σ y) z :=
        L.contDiff.contDiffAt.comp z
          ((hH z (unitRadiusDoubleConeSlice_subset_spatialNonzero hz)).fderiv_right
            (m := 0) (by norm_num))
      exact hc0.continuousAt.continuousWithinAt
    exact hX_c.mul hpd_c
  obtain ⟨M₀, hM₀⟩ := isCompact_unitRadiusDoubleConeSlice.exists_bound_of_continuousOn hDH_cont
  let M_H : ℝ := max 1 M₀
  refine ⟨M_H, le_max_left 1 M₀, fun ε x hx => ?_⟩
  let φ : ℝ → ℝ := fun t => H (azimuthalShiftMap t x)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (DH (azimuthalShiftMap s x)) s := by
    intro s
    have hzs_slice : azimuthalShiftMap s x ∈ UnitRadiusDoubleConeSlice :=
      azimuthalShiftMap_mem_unitRadiusDoubleConeSlice s hx
    have hzs_sp : azimuthalShiftMap s x ∈ SpatialNonzero :=
      unitRadiusDoubleConeSlice_subset_spatialNonzero hzs_slice
    have hH_d : DifferentiableAt ℝ H (azimuthalShiftMap s x) :=
      (hH _ hzs_sp).differentiableAt one_ne_zero
    have horb : HasDerivAt (fun t : ℝ => azimuthalShiftMap t x)
        (fgVDNGaugeVec (azimuthalShiftMap s x)) s :=
      hasDerivAt_pi.mpr (hasDerivAt_azimuthalShiftMap_orbit x s)
    let L : Spacetime4 →L[ℝ] ℝ := fderiv ℝ H (azimuthalShiftMap s x)
    have hcomp : HasDerivAt φ (L (fgVDNGaugeVec (azimuthalShiftMap s x))) s :=
      hH_d.hasFDerivAt.comp_hasDerivAt s horb
    have hval : L (fgVDNGaugeVec (azimuthalShiftMap s x)) =
        DH (azimuthalShiftMap s x) := by
      calc L (fgVDNGaugeVec (azimuthalShiftMap s x))
          = L (∑ σ : Fin 4, fgVDNGaugeVec (azimuthalShiftMap s x) σ • Pi.single σ (1 : ℝ)) :=
            congrArg L (spacetime4_eq_sum_single _)
        _ = DH (azimuthalShiftMap s x) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [map_smul, smul_eq_mul]
            rfl
    rwa [hval] at hcomp
  have hDH_bound : ∀ s : ℝ, |DH (azimuthalShiftMap s x)| ≤ M_H := by
    intro s
    have hnorm := hM₀ (azimuthalShiftMap s x)
      (azimuthalShiftMap_mem_unitRadiusDoubleConeSlice s hx)
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans hnorm (le_max_right 1 M₀)
  have hseg : ∀ {a b : ℝ}, a < b → |φ b - φ a| ≤ M_H * (b - a) := by
    intro a b hab
    have hcont : ContinuousOn φ (Set.Icc a b) :=
      fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo a b) :=
      fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope φ hab hcont hdiff
    have hdξ : deriv φ ξ = DH (azimuthalShiftMap ξ x) := (hφ_deriv ξ).deriv
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [hdξ, eq_div_iff (ne_of_gt hba)] at hslope
    rw [← hslope, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right (hDH_bound ξ) (le_of_lt hba)
  have hφ0 : φ 0 = H x := by simp [φ, azimuthalShiftMap_zero]
  rcases lt_trichotomy (-ε) 0 with hlt | heq | hgt
  · have h := hseg hlt
    rw [hφ0, abs_sub_comm, sub_neg_eq_add, zero_add] at h
    have hpos : 0 < ε := neg_lt_zero.mp hlt
    rwa [abs_of_pos hpos]
  · have h0 : ε = 0 := neg_eq_zero.mp heq
    subst h0; simp [azimuthalShiftMap_zero]
  · have h := hseg hgt
    rw [hφ0, sub_zero] at h
    have hneg : ε < 0 := neg_pos.mp hgt
    rwa [abs_of_neg hneg]

theorem exists_scalar_comp_azimuthalShiftMap_c2_lip {G : Spacetime4 → ℝ}
    (hG : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 3 G z) :
    ∃ C_G : ℝ, 1 ≤ C_G ∧
      ∀ ε ∈ Set.Icc (-1 : ℝ) 1,
        BoundedC2Ambient (fun x => G (azimuthalShiftMap (-ε) x)) C_G ∧
        BoundedC2Ambient (fun x => G (azimuthalShiftMap (-ε) x) - G x) (C_G * |ε|) := by
  obtain ⟨C_J, hCJ_ge, hJ_approx⟩ := exists_jacobianMat_azimuthalShiftMap_c2_approx
  have hG2 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 2 G z :=
    fun z hz => (hG z hz).of_le (by norm_num)
  have hG1 : ∀ z ∈ SpatialNonzero, ContDiffAt ℝ 1 G z :=
    fun z hz => (hG z hz).of_le (by norm_num)
  have hdG_c2 : ∀ σ : Fin 4, ∀ z ∈ SpatialNonzero,
      ContDiffAt ℝ 2 (fun y => partialDeriv G σ y) z := by
    intro σ z hz
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))
    exact L.contDiff.contDiffAt.comp z ((hG z hz).fderiv_right (m := 2) (by norm_num))
  have hd2G_c1 : ∀ σ η : Fin 4, ∀ z ∈ SpatialNonzero,
      ContDiffAt ℝ 1 (fun w => partialDeriv (fun y => partialDeriv G σ y) η w) z := by
    intro σ η z hz
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single η (1 : ℝ))
    exact L.contDiff.contDiffAt.comp z ((hdG_c2 σ z hz).fderiv_right (m := 1) (by norm_num))
  obtain ⟨M_G, hMG_ge, hMG⟩ := exists_boundedC2Ambient hG2
  obtain ⟨L0, hL0_ge, hL0⟩ := exists_azimuthalShiftMap_orbit_lip hG1
  choose L1f hL1f_ge hL1f using fun κ : Fin 4 =>
    exists_azimuthalShiftMap_orbit_lip (fun z hz => (hdG_c2 κ z hz).of_le (by norm_num))
  choose L2f hL2f_ge hL2f using fun p : Fin 4 × Fin 4 =>
    exists_azimuthalShiftMap_orbit_lip (hd2G_c1 p.1 p.2)
  let L1 : ℝ := ∑ κ : Fin 4, L1f κ
  let L2 : ℝ := ∑ p : Fin 4 × Fin 4, L2f p
  have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun κ _ => by linarith [hL1f_ge κ]
  have hL2_nn : 0 ≤ L2 := Finset.sum_nonneg fun p _ => by linarith [hL2f_ge p]
  let B_lip : ℝ := L0 + L1 + L2 + 64 * M_G * C_J ^ 2
  let C_G : ℝ := M_G + B_lip
  have hBlip_ge : 1 ≤ B_lip := by dsimp [B_lip]; nlinarith
  refine ⟨C_G, by dsimp [C_G]; linarith, fun ε hε_mem => ?_⟩
  have hε : |ε| ≤ 1 := abs_le.mpr hε_mem
  have hcomp_c2 : ∀ z ∈ SpatialNonzero,
      ContDiffAt ℝ 2 (fun y => G (azimuthalShiftMap (-ε) y)) z :=
    fun z hz => (hG2 _ (azimuthalShiftMap_mem_spatialNonzero (-ε) hz)).comp z
      (contDiffAt_azimuthalShiftMap (-ε) 2 hz)
  have hdiff_B : BoundedC2Ambient
      (fun x => G (azimuthalShiftMap (-ε) x) - G x) (B_lip * |ε|) := by
    refine ⟨fun z hz => (hcomp_c2 z hz).sub (hG2 z hz), fun x hx => ?_⟩
    have hx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hx
    have hzx_slice := azimuthalShiftMap_mem_unitRadiusDoubleConeSlice (-ε) hx
    have hzx_sp := unitRadiusDoubleConeSlice_subset_spatialNonzero hzx_slice
    rcases hMG.2 (azimuthalShiftMap (-ε) x) hzx_slice with ⟨hGz0, hGz1, hGz2⟩
    have hΨ_coord : ∀ y ∈ SpatialNonzero, ∀ α : Fin 4,
        DifferentiableAt ℝ (fun w => azimuthalShiftMap (-ε) w α) y :=
      fun y hy α => (contDiffAt_azimuthalShiftMap_coord (-ε) 1 α hy).differentiableAt one_ne_zero
    have hpd1_comp : ∀ y ∈ SpatialNonzero, ∀ κ : Fin 4,
        partialDeriv (fun w => G (azimuthalShiftMap (-ε) w)) κ y =
          ∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) y) *
            jacobianMat (azimuthalShiftMap (-ε)) y σ κ :=
      fun y hy κ => partialDeriv_comp
        ((hG1 _ (azimuthalShiftMap_mem_spatialNonzero (-ε) hy)).differentiableAt one_ne_zero)
        (hΨ_coord y hy) κ
    refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
    · calc |G (azimuthalShiftMap (-ε) x) - G x| ≤ L0 * |ε| := hL0 ε x hx
        _ ≤ B_lip * |ε| := mul_le_mul_of_nonneg_right
            (by dsimp [B_lip]; nlinarith [abs_nonneg ε]) (abs_nonneg ε)
    · rw [partialDeriv_sub ((hcomp_c2 x hx_sp).differentiableAt (by norm_num))
          (hMG.differentiableAt hx_sp) κ,
        hpd1_comp x hx_sp κ]
      have hsplit1 :
          (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x σ κ) - partialDeriv G κ x =
          (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0))) +
          (partialDeriv G κ (azimuthalShiftMap (-ε) x) - partialDeriv G κ x) := by
        have hdelta : ∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            (if κ = σ then (1 : ℝ) else 0) =
            partialDeriv G κ (azimuthalShiftMap (-ε) x) := by simp
        calc (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              jacobianMat (azimuthalShiftMap (-ε)) x σ κ) - partialDeriv G κ x
            = (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
                (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0))) +
              (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
                (if κ = σ then (1 : ℝ) else 0)) - partialDeriv G κ x := by
                simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
          _ = _ := by rw [hdelta]; ring
      rw [hsplit1]
      have hsum_b : |∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
          (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0))| ≤
          4 * (M_G * (C_J * |ε|)) := by
        calc |∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0))|
            ≤ ∑ σ : Fin 4, |partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Fin 4, (M_G * (C_J * |ε|)) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hGz1 σ) (((hJ_approx ε hε_mem σ κ).2.1.2 x hx).1)
                (abs_nonneg _) (by linarith)
          _ = 4 * (M_G * (C_J * |ε|)) := by simp
      have hlip1 : |partialDeriv G κ (azimuthalShiftMap (-ε) x) - partialDeriv G κ x| ≤ L1 * |ε| := by
        have hle : L1f κ ≤ L1 := Finset.single_le_sum (f := L1f)
          (fun κ' _ => by linarith [hL1f_ge κ']) (Finset.mem_univ κ)
        exact le_trans (hL1f κ ε x hx) (mul_le_mul_of_nonneg_right hle (abs_nonneg ε))
      have htri := abs_add_le
        (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
          (jacobianMat (azimuthalShiftMap (-ε)) x σ κ - (if κ = σ then 1 else 0)))
        (partialDeriv G κ (azimuthalShiftMap (-ε) x) - partialDeriv G κ x)
      have hCJ_sq : C_J ≤ C_J ^ 2 := by nlinarith
      have hCJ_le : 4 * M_G * C_J ≤ 64 * M_G * C_J ^ 2 := by
        have h1 : (4 * M_G) * C_J ≤ (4 * M_G) * C_J ^ 2 :=
          mul_le_mul_of_nonneg_left hCJ_sq (by positivity)
        have h2 : 0 ≤ M_G * C_J ^ 2 := by positivity
        linarith
      have htot : 4 * (M_G * (C_J * |ε|)) + L1 * |ε| ≤ B_lip * |ε| := by
        calc 4 * (M_G * (C_J * |ε|)) + L1 * |ε|
            = (4 * M_G * C_J + L1) * |ε| := by ring
          _ ≤ B_lip * |ε| := mul_le_mul_of_nonneg_right
              (by dsimp [B_lip]; linarith) (abs_nonneg ε)
      linarith
    · have hev : (fun y => partialDeriv (fun w => G (azimuthalShiftMap (-ε) w) - G w) κ y) =ᶠ[𝓝 x]
          fun y => (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) y) *
            jacobianMat (azimuthalShiftMap (-ε)) y σ κ) - partialDeriv G κ y := by
        filter_upwards [spatialNonzero_mem_nhds hx_sp] with y hy
        rw [partialDeriv_sub ((hcomp_c2 y hy).differentiableAt (by norm_num))
          (hMG.differentiableAt hy) κ, hpd1_comp y hy κ]
      rw [partialDeriv, hev.fderiv_eq]
      change |partialDeriv (fun y =>
        (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) y) *
          jacobianMat (azimuthalShiftMap (-ε)) y σ κ) - partialDeriv G κ y) τ x| ≤ _
      have hdG_comp_d : ∀ σ : Fin 4,
          DifferentiableAt ℝ (fun y => partialDeriv G σ (azimuthalShiftMap (-ε) y)) x :=
        fun σ => DifferentiableAt.comp (g := fun z => partialDeriv G σ z) x
          ((hdG_c2 σ _ hzx_sp).differentiableAt (by norm_num))
          (differentiableAt_pi.mpr (hΨ_coord x hx_sp))
      have hJ_d : ∀ σ : Fin 4,
          DifferentiableAt ℝ (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ) x :=
        fun σ => differentiableAt_jacobianMat_entry (-ε) hx_sp σ κ
      rw [partialDeriv_sub
        (DifferentiableAt.fun_sum fun σ _ => (hdG_comp_d σ).fun_mul (hJ_d σ))
        (hMG.differentiableAt_pd hx_sp κ) τ,
        partialDeriv_finset_sum Finset.univ
          (fun σ _ => (hdG_comp_d σ).fun_mul (hJ_d σ)) τ]
      have hterm2 : ∀ σ : Fin 4,
          partialDeriv (fun y => partialDeriv G σ (azimuthalShiftMap (-ε) y) *
            jacobianMat (azimuthalShiftMap (-ε)) y σ κ) τ x =
          (∑ η : Fin 4, partialDeriv (fun z => partialDeriv G σ z) η (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x η τ) *
            jacobianMat (azimuthalShiftMap (-ε)) x σ κ +
          partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
              (if κ = σ then 1 else 0)) τ x := by
        intro σ
        rw [partialDeriv_mul (hdG_comp_d σ) (hJ_d σ) τ,
          partialDeriv_comp ((hdG_c2 σ _ hzx_sp).differentiableAt (by norm_num))
            (hΨ_coord x hx_sp) τ,
          partialDeriv_sub (hJ_d σ) (differentiableAt_const _) τ,
          partialDeriv_const, sub_zero]
      simp_rw [hterm2]
      let H2 : Fin 4 → Fin 4 → ℝ := fun σ η =>
        partialDeriv (fun z => partialDeriv G σ z) η (azimuthalShiftMap (-ε) x)
      let Jx : Fin 4 → Fin 4 → ℝ := fun α μ => jacobianMat (azimuthalShiftMap (-ε)) x α μ
      let ΔJx : Fin 4 → Fin 4 → ℝ := fun α μ =>
        jacobianMat (azimuthalShiftMap (-ε)) x α μ - (if μ = α then 1 else 0)
      have hJ_decomp : ∀ α μ : Fin 4, Jx α μ = (if μ = α then 1 else 0) + ΔJx α μ := by
        intro α μ; dsimp [Jx, ΔJx]; ring
      have hsplit2 :
          (∑ σ : Fin 4, ((∑ η : Fin 4, H2 σ η * Jx η τ) * Jx σ κ +
            partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
                (if κ = σ then 1 else 0)) τ x)) -
            partialDeriv (fun y => partialDeriv G κ y) τ x =
          (∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ)) +
          (∑ σ : Fin 4, H2 σ τ * ΔJx σ κ) +
          (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
              (if κ = σ then 1 else 0)) τ x) +
          (H2 κ τ - partialDeriv (fun y => partialDeriv G κ y) τ x) := by
        have hid_η : ∀ σ : Fin 4,
            (∑ η : Fin 4, H2 σ η * Jx η τ) * Jx σ κ =
              (∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ)) +
                H2 σ τ * (if κ = σ then 1 else 0) + H2 σ τ * ΔJx σ κ := by
          intro σ
          have h1 : ∑ η : Fin 4, H2 σ η * Jx η τ =
              (∑ η : Fin 4, H2 σ η * ΔJx η τ) + H2 σ τ := by
            conv_lhs =>
              arg 2; ext η
              rw [hJ_decomp η τ, mul_add]
            rw [Finset.sum_add_distrib]
            have hd : ∑ η : Fin 4, H2 σ η * (if τ = η then (1 : ℝ) else 0) = H2 σ τ := by simp
            rw [hd]; ring
          rw [h1, add_mul, Finset.sum_mul]
          conv_lhs =>
            arg 2
            rw [hJ_decomp σ κ, mul_add]
          have hmul_assoc : ∀ η : Fin 4,
              H2 σ η * ΔJx η τ * Jx σ κ = H2 σ η * (ΔJx η τ * Jx σ κ) :=
            fun _ => mul_assoc _ _ _
          simp_rw [hmul_assoc]
          ring
        have hd_σ : ∑ σ : Fin 4, H2 σ τ * (if κ = σ then (1 : ℝ) else 0) = H2 κ τ := by simp
        simp_rw [hid_η]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hd_σ]
        ring
      change |(∑ σ : Fin 4, ((∑ η : Fin 4, H2 σ η * Jx η τ) * Jx σ κ +
        partialDeriv G σ (azimuthalShiftMap (-ε) x) *
          partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
            (if κ = σ then 1 else 0)) τ x)) -
        partialDeriv (fun y => partialDeriv G κ y) τ x| ≤ _
      rw [hsplit2]
      have b_s1 : |∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ)| ≤
          16 * (M_G * ((C_J * |ε|) * C_J)) := by
        calc |∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ)|
            ≤ ∑ σ : Fin 4, |∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ σ : Fin 4, ∑ η : Fin 4, |H2 σ η * (ΔJx η τ * Jx σ κ)| :=
              Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Fin 4, ∑ _η : Fin 4, (M_G * ((C_J * |ε|) * C_J)) := by
              refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun η _ => ?_
              rw [abs_mul, abs_mul]
              refine mul_le_mul (hGz2 σ η) ?_ (by positivity) (by linarith)
              exact mul_le_mul (((hJ_approx ε hε_mem η τ).2.1.2 x hx).1)
                (((hJ_approx ε hε_mem σ κ).1.2 x hx).1) (abs_nonneg _) (by positivity)
          _ = 16 * (M_G * ((C_J * |ε|) * C_J)) := by simp; ring
      have b_s2 : |∑ σ : Fin 4, H2 σ τ * ΔJx σ κ| ≤ 4 * (M_G * (C_J * |ε|)) := by
        calc |∑ σ : Fin 4, H2 σ τ * ΔJx σ κ|
            ≤ ∑ σ : Fin 4, |H2 σ τ * ΔJx σ κ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Fin 4, (M_G * (C_J * |ε|)) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hGz2 σ τ) (((hJ_approx ε hε_mem σ κ).2.1.2 x hx).1)
                (abs_nonneg _) (by linarith)
          _ = 4 * (M_G * (C_J * |ε|)) := by simp
      have b_s3 : |∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
          partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
            (if κ = σ then 1 else 0)) τ x| ≤ 4 * (M_G * (C_J * |ε|)) := by
        calc |∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
                (if κ = σ then 1 else 0)) τ x|
            ≤ ∑ σ : Fin 4, |partialDeriv G σ (azimuthalShiftMap (-ε) x) *
              partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
                (if κ = σ then 1 else 0)) τ x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _σ : Fin 4, (M_G * (C_J * |ε|)) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hGz1 σ) (((hJ_approx ε hε_mem σ κ).2.1.2 x hx).2.1 τ)
                (abs_nonneg _) (by linarith)
          _ = 4 * (M_G * (C_J * |ε|)) := by simp
      have b_s4 : |H2 κ τ - partialDeriv (fun y => partialDeriv G κ y) τ x| ≤ L2 * |ε| := by
        have hle : L2f (κ, τ) ≤ L2 := Finset.single_le_sum (f := L2f)
          (fun p _ => by linarith [hL2f_ge p]) (Finset.mem_univ (κ, τ))
        exact le_trans (hL2f (κ, τ) ε x hx) (mul_le_mul_of_nonneg_right hle (abs_nonneg ε))
      have t1 := abs_add_le
        (∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ))
        (∑ σ : Fin 4, H2 σ τ * ΔJx σ κ)
      have t2 := abs_add_le
        (∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ) +
          ∑ σ : Fin 4, H2 σ τ * ΔJx σ κ)
        (∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
          partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
            (if κ = σ then 1 else 0)) τ x)
      have t3 := abs_add_le
        (∑ σ : Fin 4, ∑ η : Fin 4, H2 σ η * (ΔJx η τ * Jx σ κ) +
          ∑ σ : Fin 4, H2 σ τ * ΔJx σ κ +
          ∑ σ : Fin 4, partialDeriv G σ (azimuthalShiftMap (-ε) x) *
            partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ -
              (if κ = σ then 1 else 0)) τ x)
        (H2 κ τ - partialDeriv (fun y => partialDeriv G κ y) τ x)
      have hCJ_sq : C_J ≤ C_J ^ 2 := by nlinarith
      have hCJ_le : 16 * M_G * C_J ^ 2 + 8 * M_G * C_J ≤ 64 * M_G * C_J ^ 2 := by
        have h1 : (8 * M_G) * C_J ≤ (8 * M_G) * C_J ^ 2 :=
          mul_le_mul_of_nonneg_left hCJ_sq (by positivity)
        have h2 : 0 ≤ M_G * C_J ^ 2 := by positivity
        linarith
      have htot :
          16 * (M_G * ((C_J * |ε|) * C_J)) + 4 * (M_G * (C_J * |ε|)) +
            4 * (M_G * (C_J * |ε|)) + L2 * |ε| ≤ B_lip * |ε| := by
        calc 16 * (M_G * ((C_J * |ε|) * C_J)) + 4 * (M_G * (C_J * |ε|)) +
              4 * (M_G * (C_J * |ε|)) + L2 * |ε|
            = (16 * M_G * C_J ^ 2 + 8 * M_G * C_J + L2) * |ε| := by ring
          _ ≤ B_lip * |ε| := mul_le_mul_of_nonneg_right
              (by dsimp [B_lip]; linarith) (abs_nonneg ε)
      linarith
  have hdiff_CG : BoundedC2Ambient
      (fun x => G (azimuthalShiftMap (-ε) x) - G x) (C_G * |ε|) :=
    hdiff_B.mono (mul_le_mul_of_nonneg_right (by dsimp [C_G]; linarith) (abs_nonneg ε))
  have hcomp_CG : BoundedC2Ambient (fun x => G (azimuthalShiftMap (-ε) x)) C_G := by
    have hrew : (fun x => G (azimuthalShiftMap (-ε) x)) =
        fun x => G x + (G (azimuthalShiftMap (-ε) x) - G x) := by funext x; ring
    rw [hrew]
    refine (hMG.add hdiff_B).mono ?_
    have : B_lip * |ε| ≤ B_lip * 1 :=
      mul_le_mul_of_nonneg_left hε (by linarith)
    dsimp [C_G]; linarith
  exact ⟨hcomp_CG, hdiff_CG⟩

/-! ## Part 4: Domain-Intrinsic `BoundedC2WithinFn`, `azimuthalPullback_c2_approx`, and Obstruction -/

/-- Domain-intrinsic `C²` bound on `UnitRadiusDoubleConeSlice` for scalar functions `ContDiffOn ℝ 2`
on `SelfSimilarDoubleCone`. -/
def BoundedC2WithinFn (f : Spacetime4 → ℝ) (B : ℝ) : Prop :=
  ContDiffOn ℝ 2 f SelfSimilarDoubleCone ∧
  ∀ x ∈ UnitRadiusDoubleConeSlice,
    |f x| ≤ B ∧
    (∀ κ : Fin 4, |partialDerivWithin SelfSimilarDoubleCone f κ x| ≤ B) ∧
    (∀ κ τ : Fin 4,
      |partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z) τ x| ≤ B)

theorem unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) : x ∈ SelfSimilarDoubleCone := by
  refine ⟨?_, ?_⟩
  · rw [hx.1]; norm_num
  · rw [hx.1]; have h1 := abs_le.mp hx.2; nlinarith

theorem BoundedC2WithinFn.nonneg {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2WithinFn f B) : 0 ≤ B :=
  le_trans (abs_nonneg _) (hf.2 _ samplePoint_mem_unitRadiusDoubleConeSlice).1

theorem BoundedC2WithinFn.mono {f : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2WithinFn f B₁) (hB : B₁ ≤ B₂) : BoundedC2WithinFn f B₂ := by
  refine ⟨hf.1, fun x hx => ?_⟩
  rcases hf.2 x hx with ⟨h0, h1, h2⟩
  exact ⟨le_trans h0 hB, fun κ => le_trans (h1 κ) hB, fun κ τ => le_trans (h2 κ τ) hB⟩

theorem BoundedC2WithinFn.of_ambient {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedC2Ambient f B) : BoundedC2WithinFn f B := by
  refine ⟨fun z hz => (hf.1 z (selfSimilarDoubleCone_subset_spatialNonzero hz)).contDiffWithinAt,
    fun x hx => ?_⟩
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hx_sp := selfSimilarDoubleCone_subset_spatialNonzero hx_cone
  rcases hf.2 x hx with ⟨h0, h1, h2⟩
  refine ⟨h0, fun κ => ?_, fun κ τ => ?_⟩
  · rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx_cone
      (hf.differentiableAt hx_sp) κ]
    exact h1 κ
  · have hev : (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun z => partialDeriv f κ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hz
        (hf.differentiableAt (selfSimilarDoubleCone_subset_spatialNonzero hz)) κ
    rw [partialDerivWithin, hev.fderivWithin_eq (hev.self_of_nhdsWithin hx_cone)]
    change |partialDerivWithin SelfSimilarDoubleCone (fun z => partialDeriv f κ z) τ x| ≤ B
    rw [partialDerivWithin_cone_eq_partialDeriv_of_differentiableAt hx_cone
      (hf.differentiableAt_pd hx_sp κ) τ]
    exact h2 κ τ

theorem partialDerivWithin_cone_add_fn {f g : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone)
    (hg : ContDiffOn ℝ 1 g SelfSimilarDoubleCone) (κ : Fin 4) :
    ∀ x ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun y => f y + g y) κ x =
        partialDerivWithin SelfSimilarDoubleCone f κ x +
          partialDerivWithin SelfSimilarDoubleCone g κ x := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (continuousOn_partialDerivWithin_of_contDiffOn (hf.add hg) le_rfl κ)
    ((continuousOn_partialDerivWithin_of_contDiffOn hf le_rfl κ).add
      (continuousOn_partialDerivWithin_of_contDiffOn hg le_rfl κ)) ?_
  intro y hy
  have hf_d : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  have hg_d : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  rw [partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDeriv_add hf_d hg_d κ]

theorem partialDerivWithin_cone_mul_fn {f g : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone)
    (hg : ContDiffOn ℝ 1 g SelfSimilarDoubleCone) (κ : Fin 4) :
    ∀ x ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun y => f y * g y) κ x =
        partialDerivWithin SelfSimilarDoubleCone f κ x * g x +
          f x * partialDerivWithin SelfSimilarDoubleCone g κ x := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (continuousOn_partialDerivWithin_of_contDiffOn (hf.mul hg) le_rfl κ)
    (((continuousOn_partialDerivWithin_of_contDiffOn hf le_rfl κ).mul hg.continuousOn).add
      (hf.continuousOn.mul (continuousOn_partialDerivWithin_of_contDiffOn hg le_rfl κ))) ?_
  intro y hy
  have hf_d : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  have hg_d : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  rw [partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDeriv_mul hf_d hg_d κ]

theorem BoundedC2WithinFn.add {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2WithinFn f B₁) (hg : BoundedC2WithinFn g B₂) :
    BoundedC2WithinFn (fun x => f x + g x) (B₁ + B₂) := by
  have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone := hf.1.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g SelfSimilarDoubleCone := hg.1.of_le (by norm_num)
  refine ⟨hf.1.add hg.1, fun x hx => ?_⟩
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  rcases hf.2 x hx with ⟨hf0, hfd1, hfd2⟩
  rcases hg.2 x hx with ⟨hg0, hgd1, hgd2⟩
  refine ⟨le_trans (abs_add_le _ _) (add_le_add hf0 hg0), fun κ => ?_, fun κ τ => ?_⟩
  · rw [partialDerivWithin_cone_add_fn hf1 hg1 κ x hx_cone]
    exact le_trans (abs_add_le _ _) (add_le_add (hfd1 κ) (hgd1 κ))
  · have hev : (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => f y + g y) κ z) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun z => partialDerivWithin SelfSimilarDoubleCone f κ z +
          partialDerivWithin SelfSimilarDoubleCone g κ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact partialDerivWithin_cone_add_fn hf1 hg1 κ z hz
    rw [partialDerivWithin, hev.fderivWithin_eq (hev.self_of_nhdsWithin hx_cone)]
    change |partialDerivWithin SelfSimilarDoubleCone
      (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z +
        partialDerivWithin SelfSimilarDoubleCone g κ z) τ x| ≤ _
    rw [partialDerivWithin_cone_add_fn
      (contDiffOn_one_partialDerivWithin_of_contDiffOn_two hf.1 κ)
      (contDiffOn_one_partialDerivWithin_of_contDiffOn_two hg.1 κ) τ x hx_cone]
    exact le_trans (abs_add_le _ _) (add_le_add (hfd2 κ τ) (hgd2 κ τ))

theorem BoundedC2WithinFn.mul {f g : Spacetime4 → ℝ} {B₁ B₂ : ℝ}
    (hf : BoundedC2WithinFn f B₁) (hg : BoundedC2WithinFn g B₂) :
    BoundedC2WithinFn (fun x => f x * g x) (4 * B₁ * B₂) := by
  have hB1 := hf.nonneg
  have hB2 := hg.nonneg
  have hf1 : ContDiffOn ℝ 1 f SelfSimilarDoubleCone := hf.1.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g SelfSimilarDoubleCone := hg.1.of_le (by norm_num)
  refine ⟨hf.1.mul hg.1, fun x hx => ?_⟩
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  rcases hf.2 x hx with ⟨hf0, hfd1, hfd2⟩
  rcases hg.2 x hx with ⟨hg0, hgd1, hgd2⟩
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · rw [abs_mul]
    have hm := mul_le_mul hf0 hg0 (abs_nonneg _) hB1
    nlinarith
  · rw [partialDerivWithin_cone_mul_fn hf1 hg1 κ x hx_cone]
    have p1 : |partialDerivWithin SelfSimilarDoubleCone f κ x * g x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hfd1 κ) hg0 (abs_nonneg _) hB1
    have p2 : |f x * partialDerivWithin SelfSimilarDoubleCone g κ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul hf0 (hgd1 κ) (abs_nonneg _) hB1
    have htri := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone f κ x * g x)
      (f x * partialDerivWithin SelfSimilarDoubleCone g κ x)
    nlinarith
  · have hev : (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => f y * g y) κ z) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun z => partialDerivWithin SelfSimilarDoubleCone f κ z * g z +
          f z * partialDerivWithin SelfSimilarDoubleCone g κ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact partialDerivWithin_cone_mul_fn hf1 hg1 κ z hz
    rw [partialDerivWithin, hev.fderivWithin_eq (hev.self_of_nhdsWithin hx_cone)]
    change |partialDerivWithin SelfSimilarDoubleCone
      (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z * g z +
        f z * partialDerivWithin SelfSimilarDoubleCone g κ z) τ x| ≤ _
    have hdfc1 := contDiffOn_one_partialDerivWithin_of_contDiffOn_two hf.1 κ
    have hdgc1 := contDiffOn_one_partialDerivWithin_of_contDiffOn_two hg.1 κ
    rw [partialDerivWithin_cone_add_fn (hdfc1.mul hg1) (hf1.mul hdgc1) τ x hx_cone,
      partialDerivWithin_cone_mul_fn hdfc1 hg1 τ x hx_cone,
      partialDerivWithin_cone_mul_fn hf1 hdgc1 τ x hx_cone]
    have p1 : |partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z) τ x * g x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hfd2 κ τ) hg0 (abs_nonneg _) hB1
    have p2 : |partialDerivWithin SelfSimilarDoubleCone f κ x *
        partialDerivWithin SelfSimilarDoubleCone g τ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hfd1 κ) (hgd1 τ) (abs_nonneg _) hB1
    have p3 : |partialDerivWithin SelfSimilarDoubleCone f τ x *
        partialDerivWithin SelfSimilarDoubleCone g κ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul (hfd1 τ) (hgd1 κ) (abs_nonneg _) hB1
    have p4 : |f x * partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone g κ z) τ x| ≤ B₁ * B₂ := by
      rw [abs_mul]; exact mul_le_mul hf0 (hgd2 κ τ) (abs_nonneg _) hB1
    have t1 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z) τ x * g x)
      (partialDerivWithin SelfSimilarDoubleCone f κ x *
        partialDerivWithin SelfSimilarDoubleCone g τ x)
    have t2 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone f τ x *
        partialDerivWithin SelfSimilarDoubleCone g κ x)
      (f x * partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone g κ z) τ x)
    have t3 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone f κ z) τ x * g x +
        partialDerivWithin SelfSimilarDoubleCone f κ x *
          partialDerivWithin SelfSimilarDoubleCone g τ x)
      (partialDerivWithin SelfSimilarDoubleCone f τ x *
        partialDerivWithin SelfSimilarDoubleCone g κ x +
        f x * partialDerivWithin SelfSimilarDoubleCone
          (fun z => partialDerivWithin SelfSimilarDoubleCone g κ z) τ x)
    nlinarith

theorem BoundedC2WithinFn.fin4_sum {F : Fin 4 → Spacetime4 → ℝ} {B : ℝ}
    (hF : ∀ i : Fin 4, BoundedC2WithinFn (F i) B) :
    BoundedC2WithinFn (fun x => ∑ i : Fin 4, F i x) (4 * B) := by
  have heq : (fun x => ∑ i : Fin 4, F i x) =
      fun x => ((F 0 x + F 1 x) + F 2 x) + F 3 x := by
    funext x; rw [Fin.sum_univ_four]
  rw [heq]
  exact ((((hF 0).add (hF 1)).add (hF 2)).add (hF 3)).mono (by linarith)

theorem partialDerivWithin_cone_comp_azimuthalShiftMap (ε : ℝ) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (κ : Fin 4) :
    ∀ x ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun w => F (azimuthalShiftMap (-ε) w)) κ x =
        ∑ σ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x σ κ := by
  have hΨ_c1 : ContDiffOn ℝ 1 (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone :=
    fun x hx => (contDiffAt_azimuthalShiftMap (-ε) 1
      (selfSimilarDoubleCone_subset_spatialNonzero hx)).contDiffWithinAt
  have hΨ_maps : Set.MapsTo (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone SelfSimilarDoubleCone :=
    fun _ hx => azimuthalShiftMap_mem_selfSimilarDoubleCone (-ε) hx
  refine eqOn_selfSimilarDoubleCone_of_interior
    (continuousOn_partialDerivWithin_of_contDiffOn (hF.comp hΨ_c1 hΨ_maps) le_rfl κ)
    (continuousOn_finsetSum Finset.univ fun σ _ =>
      ((continuousOn_partialDerivWithin_of_contDiffOn hF le_rfl σ).comp
        hΨ_c1.continuousOn hΨ_maps).mul
        (contDiffOn_two_jacobianMat_azimuthalShiftMap (-ε) σ κ).continuousOn) ?_
  intro y hy
  have hy_sp := selfSimilarDoubleCone_subset_spatialNonzero (selfSimilarDoubleConeInterior_subset hy)
  have hzy_int := azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (-ε) hy
  have hF_d : DifferentiableAt ℝ F (azimuthalShiftMap (-ε) y) :=
    (hF.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hzy_int)).differentiableAt one_ne_zero
  have hΨ_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => azimuthalShiftMap (-ε) w α) y :=
    fun α => (contDiffAt_azimuthalShiftMap_coord (-ε) 1 α hy_sp).differentiableAt one_ne_zero
  rw [partialDerivWithin_eq_partialDeriv_of_interior hy,
    partialDeriv_comp hF_d hΨ_d κ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [partialDerivWithin_eq_partialDeriv_of_interior hzy_int]

theorem BoundedC2WithinFn.comp_azimuthalShiftMap {C_J : ℝ} (hCJ_ge : 1 ≤ C_J)
    {ε : ℝ}
    (hJ : ∀ α μ : Fin 4, BoundedC2Ambient (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ) C_J)
    {F : Spacetime4 → ℝ} {B : ℝ} (hF : BoundedC2WithinFn F B) :
    BoundedC2WithinFn (fun x => F (azimuthalShiftMap (-ε) x)) (24 * C_J ^ 2 * B) := by
  have hB_nn := hF.nonneg
  have hF1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone := hF.1.of_le (by norm_num)
  have hΨ_c2 : ContDiffOn ℝ 2 (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone :=
    fun x hx => (contDiffAt_azimuthalShiftMap (-ε) 2
      (selfSimilarDoubleCone_subset_spatialNonzero hx)).contDiffWithinAt
  have hΨ_maps : Set.MapsTo (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone SelfSimilarDoubleCone :=
    fun _ hx => azimuthalShiftMap_mem_selfSimilarDoubleCone (-ε) hx
  refine ⟨hF.1.comp hΨ_c2 hΨ_maps, fun x hx => ?_⟩
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hzx_slice := azimuthalShiftMap_mem_unitRadiusDoubleConeSlice (-ε) hx
  rcases hF.2 (azimuthalShiftMap (-ε) x) hzx_slice with ⟨h0, h1, h2⟩
  have hCJ_sq : C_J ≤ C_J ^ 2 := by nlinarith
  have h1_le_24 : 1 ≤ 24 * C_J ^ 2 := by nlinarith
  have h4_le_24 : 4 * C_J ≤ 24 * C_J ^ 2 := by
    have : 4 * C_J ≤ 4 * C_J ^ 2 := mul_le_mul_of_nonneg_left hCJ_sq (by norm_num)
    nlinarith
  have hJ_w : ∀ α μ : Fin 4,
      BoundedC2WithinFn (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α μ) C_J :=
    fun α μ => BoundedC2WithinFn.of_ambient (hJ α μ)
  refine ⟨?_, fun κ => ?_, fun κ τ => ?_⟩
  · calc |F (azimuthalShiftMap (-ε) x)| ≤ B := h0
      _ = 1 * B := (one_mul B).symm
      _ ≤ (24 * C_J ^ 2) * B := mul_le_mul_of_nonneg_right h1_le_24 hB_nn
  · rw [partialDerivWithin_cone_comp_azimuthalShiftMap ε hF1 κ x hx_cone]
    calc |∑ σ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x σ κ|
        ≤ ∑ σ : Fin 4,
          |partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x σ κ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Fin 4, (B * C_J) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [abs_mul]
          exact mul_le_mul (h1 σ) (((hJ σ κ).2 x hx).1) (abs_nonneg _) hB_nn
      _ = (4 * C_J) * B := by simp; ring
      _ ≤ (24 * C_J ^ 2) * B := mul_le_mul_of_nonneg_right h4_le_24 hB_nn
  · have hev : (fun z => partialDerivWithin SelfSimilarDoubleCone
        (fun w => F (azimuthalShiftMap (-ε) w)) κ z) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun z => (((partialDerivWithin SelfSimilarDoubleCone F 0 (azimuthalShiftMap (-ε) z) *
            jacobianMat (azimuthalShiftMap (-ε)) z 0 κ) +
          (partialDerivWithin SelfSimilarDoubleCone F 1 (azimuthalShiftMap (-ε) z) *
            jacobianMat (azimuthalShiftMap (-ε)) z 1 κ)) +
          (partialDerivWithin SelfSimilarDoubleCone F 2 (azimuthalShiftMap (-ε) z) *
            jacobianMat (azimuthalShiftMap (-ε)) z 2 κ)) +
          (partialDerivWithin SelfSimilarDoubleCone F 3 (azimuthalShiftMap (-ε) z) *
            jacobianMat (azimuthalShiftMap (-ε)) z 3 κ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [partialDerivWithin_cone_comp_azimuthalShiftMap ε hF1 κ z hz, Fin.sum_univ_four]
    rw [partialDerivWithin, hev.fderivWithin_eq (hev.self_of_nhdsWithin hx_cone)]
    let term : Fin 4 → Spacetime4 → ℝ := fun σ z =>
      partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) z) *
        jacobianMat (azimuthalShiftMap (-ε)) z σ κ
    change |partialDerivWithin SelfSimilarDoubleCone
      (fun z => ((term 0 z + term 1 z) + term 2 z) + term 3 z) τ x| ≤ _
    have hterm_c1 : ∀ σ : Fin 4, ContDiffOn ℝ 1 (term σ) SelfSimilarDoubleCone := by
      intro σ
      exact ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two hF.1 σ).comp
        (hΨ_c2.of_le (by norm_num)) hΨ_maps).mul
        ((hJ_w σ κ).1.of_le (by norm_num))
    rw [partialDerivWithin_cone_add_fn
        (((hterm_c1 0).add (hterm_c1 1)).add (hterm_c1 2)) (hterm_c1 3) τ x hx_cone,
      partialDerivWithin_cone_add_fn
        ((hterm_c1 0).add (hterm_c1 1)) (hterm_c1 2) τ x hx_cone,
      partialDerivWithin_cone_add_fn (hterm_c1 0) (hterm_c1 1) τ x hx_cone]
    have hterm_b : ∀ σ : Fin 4,
        |partialDerivWithin SelfSimilarDoubleCone (term σ) τ x| ≤ 5 * C_J ^ 2 * B := by
      intro σ
      have hdF_c1 := contDiffOn_one_partialDerivWithin_of_contDiffOn_two hF.1 σ
      have hdF_comp : ContDiffOn ℝ 1
          (fun z => partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) z))
          SelfSimilarDoubleCone :=
        hdF_c1.comp (hΨ_c2.of_le (by norm_num)) hΨ_maps
      dsimp only [term]
      rw [partialDerivWithin_cone_mul_fn hdF_comp
        ((hJ_w σ κ).1.of_le (by norm_num)) τ x hx_cone,
        partialDerivWithin_cone_comp_azimuthalShiftMap ε hdF_c1 τ x hx_cone]
      have p1 : |(∑ η : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
            (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x η τ) *
          jacobianMat (azimuthalShiftMap (-ε)) x σ κ| ≤ 4 * C_J ^ 2 * B := by
        rw [abs_mul]
        have hs : |∑ η : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone
              (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
              (azimuthalShiftMap (-ε) x) *
              jacobianMat (azimuthalShiftMap (-ε)) x η τ| ≤ 4 * (B * C_J) := by
          calc |∑ η : Fin 4,
                partialDerivWithin SelfSimilarDoubleCone
                  (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
                  (azimuthalShiftMap (-ε) x) *
                  jacobianMat (azimuthalShiftMap (-ε)) x η τ|
              ≤ ∑ η : Fin 4,
                |partialDerivWithin SelfSimilarDoubleCone
                  (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
                  (azimuthalShiftMap (-ε) x) *
                  jacobianMat (azimuthalShiftMap (-ε)) x η τ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _η : Fin 4, (B * C_J) := by
                refine Finset.sum_le_sum fun η _ => ?_
                rw [abs_mul]
                exact mul_le_mul (h2 σ η) (((hJ η τ).2 x hx).1) (abs_nonneg _) hB_nn
            _ = 4 * (B * C_J) := by simp
        calc |∑ η : Fin 4,
              partialDerivWithin SelfSimilarDoubleCone
                (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
                (azimuthalShiftMap (-ε) x) *
                jacobianMat (azimuthalShiftMap (-ε)) x η τ| *
              |jacobianMat (azimuthalShiftMap (-ε)) x σ κ|
            ≤ (4 * (B * C_J)) * C_J :=
              mul_le_mul hs (((hJ σ κ).2 x hx).1) (abs_nonneg _) (by positivity)
          _ = 4 * C_J ^ 2 * B := by ring
      have p2 : |partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x) *
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ) τ x| ≤ C_J ^ 2 * B := by
        rw [abs_mul]
        calc |partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x)| *
              |partialDerivWithin SelfSimilarDoubleCone
                (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ) τ x|
            ≤ B * C_J := mul_le_mul (h1 σ) (((hJ_w σ κ).2 x hx).2.1 τ) (abs_nonneg _) hB_nn
          _ = C_J * B := by ring
          _ ≤ C_J ^ 2 * B := mul_le_mul_of_nonneg_right hCJ_sq hB_nn
      have htri := abs_add_le
        ((∑ η : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => partialDerivWithin SelfSimilarDoubleCone F σ z) η
            (azimuthalShiftMap (-ε) x) *
            jacobianMat (azimuthalShiftMap (-ε)) x η τ) *
          jacobianMat (azimuthalShiftMap (-ε)) x σ κ)
        (partialDerivWithin SelfSimilarDoubleCone F σ (azimuthalShiftMap (-ε) x) *
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ κ) τ x)
      linarith
    have b0 := hterm_b 0
    have b1 := hterm_b 1
    have b2 := hterm_b 2
    have b3 := hterm_b 3
    have t1 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone (term 0) τ x)
      (partialDerivWithin SelfSimilarDoubleCone (term 1) τ x)
    have t2 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone (term 0) τ x +
        partialDerivWithin SelfSimilarDoubleCone (term 1) τ x)
      (partialDerivWithin SelfSimilarDoubleCone (term 2) τ x)
    have t3 := abs_add_le
      (partialDerivWithin SelfSimilarDoubleCone (term 0) τ x +
        partialDerivWithin SelfSimilarDoubleCone (term 1) τ x +
        partialDerivWithin SelfSimilarDoubleCone (term 2) τ x)
      (partialDerivWithin SelfSimilarDoubleCone (term 3) τ x)
    have h20_le : 20 * C_J ^ 2 * B ≤ 24 * C_J ^ 2 * B := by
      have : 0 ≤ C_J ^ 2 * B := by positivity
      linarith
    linarith

private abbrev vdnDelta2J (ε : ℝ) (α κ : Fin 4) (x : Spacetime4) : ℝ :=
  jacobianMat (azimuthalShiftMap (-ε)) x α κ -
    ((if κ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α κ)

private abbrev vdnDelta1J (ε : ℝ) (α κ : Fin 4) (x : Spacetime4) : ℝ :=
  jacobianMat (azimuthalShiftMap (-ε)) x α κ - (if κ = α then 1 else 0)

private abbrev vdnJlin (ε : ℝ) (α κ : Fin 4) (x : Spacetime4) : ℝ :=
  (if κ = α then 1 else 0) - ε * jacobianMat fgVDNGaugeVec x α κ

private theorem pullbackMetric_vdnSeed_sub_fgModel_decomp
    (ε : ℝ) (μ ν : Fin 4) (x : Spacetime4) :
    pullbackMetric (azimuthalShiftMap (-ε))
      (fun z => minkowskiMetric + ε • fgVDNLinearWave z) x μ ν -
      (minkowskiMetric + ε • fgAxialQuadrupoleWave x) μ ν =
    (∑ β : Fin 4, ∑ α : Fin 4,
      ε ^ 2 * (minkowskiMetric α β *
        (jacobianMat fgVDNGaugeVec x α μ * jacobianMat fgVDNGaugeVec x β ν))) +
    (∑ β : Fin 4, ∑ α : Fin 4,
      minkowskiMetric α β * (vdnDelta2J ε α μ x * jacobianMat (azimuthalShiftMap (-ε)) x β ν)) +
    (∑ β : Fin 4, ∑ α : Fin 4,
      minkowskiMetric α β * (vdnJlin ε α μ x * vdnDelta2J ε β ν x)) +
    (∑ β : Fin 4, ∑ α : Fin 4,
      (ε * vdnDelta1J ε α μ x) *
        (fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
          jacobianMat (azimuthalShiftMap (-ε)) x β ν)) +
    (∑ β : Fin 4, ∑ α : Fin 4,
      fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
        ((if μ = α then (1 : ℝ) else 0) * (ε * vdnDelta1J ε β ν x))) +
    ε * (fgVDNLinearWave (azimuthalShiftMap (-ε) x) μ ν - fgVDNLinearWave x μ ν) := by
  simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    fgVDNLinearWave, lieDerivMetric, Matrix.of_apply, partialDeriv_const,
    mul_zero, zero_add, jacobianMat, vdnDelta2J, vdnDelta1J, vdnJlin]
  simp only [Fin.sum_univ_four, minkowskiMetric, Matrix.diagonal_apply, Fin.isValue]
  fin_cases μ <;> fin_cases ν <;> simp <;> ring

private theorem exists_pullbackMetric_vdnSeed_sub_fgModel_c2_bound
    {C_J : ℝ} (hCJ_ge : 1 ≤ C_J)
    (hJ_approx : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ α μ : Fin 4,
      BoundedC2Ambient (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α μ) C_J ∧
      BoundedC2Ambient (vdnDelta1J ε α μ) (C_J * |ε|) ∧
      BoundedC2Ambient (vdnDelta2J ε α μ) (C_J * ε ^ 2)) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ μ ν : Fin 4,
        BoundedC2WithinFn
          (fun x => pullbackMetric (azimuthalShiftMap (-ε))
            (fun z => minkowskiMetric + ε • fgVDNLinearWave z) x μ ν -
            (minkowskiMetric + ε • fgAxialQuadrupoleWave x) μ ν)
          (C_B * ε ^ 2) := by
  have hG_all : ∃ C_G : ℝ, 1 ≤ C_G ∧
      ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : Fin 4,
        BoundedC2Ambient (fun x => fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β) C_G ∧
        BoundedC2Ambient
          (fun x => fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β - fgVDNLinearWave x α β)
          (C_G * |ε|) := by
    choose CGf hCGf_ge hCGf using fun p : Fin 4 × Fin 4 =>
      exists_scalar_comp_azimuthalShiftMap_c2_lip
        (fun z hz => contDiffAt_fgVDNLinearWave_entry 3 p.1 p.2 hz)
    let CGtot : ℝ := 1 + ∑ p : Fin 4 × Fin 4, CGf p
    have hsum_nn : 0 ≤ ∑ p : Fin 4 × Fin 4, CGf p :=
      Finset.sum_nonneg fun p _ => by linarith [hCGf_ge p]
    refine ⟨CGtot, by dsimp [CGtot]; linarith, fun ε hε α β => ?_⟩
    have hle : CGf (α, β) ≤ CGtot := by
      have hs : CGf (α, β) ≤ ∑ p : Fin 4 × Fin 4, CGf p :=
        Finset.single_le_sum (f := CGf) (fun p _ => by linarith [hCGf_ge p])
          (Finset.mem_univ (α, β))
      dsimp [CGtot]; linarith
    exact ⟨((hCGf (α, β) ε hε).1).mono hle,
      ((hCGf (α, β) ε hε).2).mono (mul_le_mul_of_nonneg_right hle (abs_nonneg ε))⟩
  obtain ⟨C_G, hCG_ge, hG_lip⟩ := hG_all
  have hJX_all : ∃ M_JX : ℝ, 1 ≤ M_JX ∧
      ∀ α μ : Fin 4, BoundedC2Ambient (fun x => jacobianMat fgVDNGaugeVec x α μ) M_JX := by
    have hJX_c2 : ∀ α μ : Fin 4, ∀ z ∈ SpatialNonzero,
        ContDiffAt ℝ 2 (fun y => jacobianMat fgVDNGaugeVec y α μ) z := by
      intro α μ z hz
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
      exact L.contDiff.contDiffAt.comp z
        ((contDiffAt_fgVDNGaugeVec_coord 3 α hz).fderiv_right (m := 2) (by norm_num))
    choose Mf hMf_ge hMf using fun p : Fin 4 × Fin 4 => exists_boundedC2Ambient (hJX_c2 p.1 p.2)
    let Mtot : ℝ := 1 + ∑ p : Fin 4 × Fin 4, Mf p
    refine ⟨Mtot, by
      have : 0 ≤ ∑ p : Fin 4 × Fin 4, Mf p := Finset.sum_nonneg fun p _ => (hMf p).nonneg
      dsimp [Mtot]; linarith, fun α μ => ?_⟩
    have hs : Mf (α, μ) ≤ ∑ p : Fin 4 × Fin 4, Mf p :=
      Finset.single_le_sum (f := Mf) (fun p _ => (hMf p).nonneg) (Finset.mem_univ (α, μ))
    exact (hMf (α, μ)).mono (by dsimp [Mtot]; linarith)
  obtain ⟨M_JX, hMJX_ge, hJX⟩ := hJX_all
  let C_B : ℝ := 4096 * (M_JX ^ 2 + C_J ^ 2 * (1 + M_JX + C_G))
  have hCB_nn : 0 ≤ C_B := by dsimp [C_B]; positivity
  refine ⟨C_B, hCB_nn, fun ε hε_mem μ ν => ?_⟩
  have hε : |ε| ≤ 1 := abs_le.mpr hε_mem
  have hη_abs : ∀ α β : Fin 4, |minkowskiMetric α β| ≤ 1 := by
    intro α β; fin_cases α <;> fin_cases β <;> norm_num [minkowskiMetric]
  have he_sq : |ε| * |ε| = ε ^ 2 := by rw [← sq_abs, sq]
  have b_s1 : BoundedC2Ambient
      (fun x => ∑ β : Fin 4, ∑ α : Fin 4,
        ε ^ 2 * (minkowskiMetric α β *
          (jacobianMat fgVDNGaugeVec x α μ * jacobianMat fgVDNGaugeVec x β ν)))
      (64 * M_JX ^ 2 * ε ^ 2) := by
    have h_inner : ∀ β α : Fin 4, BoundedC2Ambient
        (fun x => ε ^ 2 * (minkowskiMetric α β *
          (jacobianMat fgVDNGaugeVec x α μ * jacobianMat fgVDNGaugeVec x β ν)))
        (4 * M_JX ^ 2 * ε ^ 2) := by
      intro β α
      have hm := ((hJX α μ).mul (hJX β ν)).const_mul (minkowskiMetric α β)
      have hm1 : BoundedC2Ambient
          (fun x => minkowskiMetric α β *
            (jacobianMat fgVDNGaugeVec x α μ * jacobianMat fgVDNGaugeVec x β ν))
          (4 * M_JX ^ 2) :=
        hm.mono (by
          have h1 := mul_le_mul_of_nonneg_right (hη_abs α β) (by positivity : 0 ≤ 4 * M_JX * M_JX)
          linarith [show 4 * M_JX * M_JX = 4 * M_JX ^ 2 by ring])
      have hm2 := hm1.const_mul (ε ^ 2)
      rw [abs_of_nonneg (sq_nonneg ε)] at hm2
      exact hm2.mono (by linarith)
    exact (BoundedC2Ambient.fin4_sum fun β =>
      BoundedC2Ambient.fin4_sum fun α => h_inner β α).mono (by linarith)
  have b_s2 : BoundedC2Ambient
      (fun x => ∑ β : Fin 4, ∑ α : Fin 4,
        minkowskiMetric α β * (vdnDelta2J ε α μ x * jacobianMat (azimuthalShiftMap (-ε)) x β ν))
      (64 * C_J ^ 2 * ε ^ 2) := by
    have h_inner : ∀ β α : Fin 4, BoundedC2Ambient
        (fun x => minkowskiMetric α β * (vdnDelta2J ε α μ x * jacobianMat (azimuthalShiftMap (-ε)) x β ν))
        (4 * C_J ^ 2 * ε ^ 2) := by
      intro β α
      have hm := (((hJ_approx ε hε_mem α μ).2.2).mul ((hJ_approx ε hε_mem β ν).1)).const_mul
        (minkowskiMetric α β)
      exact hm.mono (by
        have h1 := mul_le_mul_of_nonneg_right (hη_abs α β)
          (by positivity : 0 ≤ 4 * (C_J * ε ^ 2) * C_J)
        linarith [show 4 * (C_J * ε ^ 2) * C_J = 4 * C_J ^ 2 * ε ^ 2 by ring])
    exact (BoundedC2Ambient.fin4_sum fun β =>
      BoundedC2Ambient.fin4_sum fun α => h_inner β α).mono (by linarith)
  have hJlin_b : ∀ α κ : Fin 4, BoundedC2Ambient (vdnJlin ε α κ) (1 + M_JX) := by
    intro α κ
    have bc : BoundedC2Ambient (fun _ => if κ = α then (1 : ℝ) else 0) 1 :=
      (BoundedC2Ambient.const (if κ = α then (1 : ℝ) else 0)).mono (by split_ifs <;> norm_num)
    have bX : BoundedC2Ambient (fun x => ε * jacobianMat fgVDNGaugeVec x α κ) M_JX :=
      ((hJX α κ).const_mul ε).mono (by
        simpa using mul_le_mul_of_nonneg_right hε (by linarith : 0 ≤ M_JX))
    exact bc.sub bX
  have b_s3 : BoundedC2Ambient
      (fun x => ∑ β : Fin 4, ∑ α : Fin 4,
        minkowskiMetric α β * (vdnJlin ε α μ x * vdnDelta2J ε β ν x))
      (64 * (1 + M_JX) * C_J * ε ^ 2) := by
    have h_inner : ∀ β α : Fin 4, BoundedC2Ambient
        (fun x => minkowskiMetric α β * (vdnJlin ε α μ x * vdnDelta2J ε β ν x))
        (4 * (1 + M_JX) * C_J * ε ^ 2) := by
      intro β α
      have hm := ((hJlin_b α μ).mul ((hJ_approx ε hε_mem β ν).2.2)).const_mul
        (minkowskiMetric α β)
      exact hm.mono (by
        have h1 := mul_le_mul_of_nonneg_right (hη_abs α β)
          (by positivity : 0 ≤ 4 * (1 + M_JX) * (C_J * ε ^ 2))
        linarith [show 4 * (1 + M_JX) * (C_J * ε ^ 2) = 4 * (1 + M_JX) * C_J * ε ^ 2 by ring])
    exact (BoundedC2Ambient.fin4_sum fun β =>
      BoundedC2Ambient.fin4_sum fun α => h_inner β α).mono (by linarith)
  have b_s4 : BoundedC2Ambient
      (fun x => ∑ β : Fin 4, ∑ α : Fin 4,
        (ε * vdnDelta1J ε α μ x) *
          (fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
            jacobianMat (azimuthalShiftMap (-ε)) x β ν))
      (256 * C_J ^ 2 * C_G * ε ^ 2) := by
    have h_inner : ∀ β α : Fin 4, BoundedC2Ambient
        (fun x => (ε * vdnDelta1J ε α μ x) *
          (fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
            jacobianMat (azimuthalShiftMap (-ε)) x β ν))
        (16 * C_J ^ 2 * C_G * ε ^ 2) := by
      intro β α
      have heΔ : BoundedC2Ambient (fun x => ε * vdnDelta1J ε α μ x) (C_J * ε ^ 2) := by
        have h := ((hJ_approx ε hε_mem α μ).2.1).const_mul ε
        exact h.mono (le_of_eq (by linear_combination C_J * he_sq))
      have hm := heΔ.mul (((hG_lip ε hε_mem α β).1).mul ((hJ_approx ε hε_mem β ν).1))
      exact hm.mono (by linarith)
    exact (BoundedC2Ambient.fin4_sum fun β =>
      BoundedC2Ambient.fin4_sum fun α => h_inner β α).mono (by linarith)
  have b_s5 : BoundedC2Ambient
      (fun x => ∑ β : Fin 4, ∑ α : Fin 4,
        fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
          ((if μ = α then (1 : ℝ) else 0) * (ε * vdnDelta1J ε β ν x)))
      (64 * C_G * C_J * ε ^ 2) := by
    have h_inner : ∀ β α : Fin 4, BoundedC2Ambient
        (fun x => fgVDNLinearWave (azimuthalShiftMap (-ε) x) α β *
          ((if μ = α then (1 : ℝ) else 0) * (ε * vdnDelta1J ε β ν x)))
        (4 * C_G * C_J * ε ^ 2) := by
      intro β α
      have heΔ : BoundedC2Ambient (fun x => ε * vdnDelta1J ε β ν x) (C_J * ε ^ 2) := by
        have h := ((hJ_approx ε hε_mem β ν).2.1).const_mul ε
        exact h.mono (le_of_eq (by linear_combination C_J * he_sq))
      have hif : BoundedC2Ambient (fun x => (if μ = α then (1 : ℝ) else 0) * (ε * vdnDelta1J ε β ν x))
          (C_J * ε ^ 2) := by
        have hc : |(if μ = α then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        exact (heΔ.const_mul _).mono
          (by simpa using mul_le_mul_of_nonneg_right hc (by positivity))
      exact (((hG_lip ε hε_mem α β).1).mul hif).mono (by linarith)
    exact (BoundedC2Ambient.fin4_sum fun β =>
      BoundedC2Ambient.fin4_sum fun α => h_inner β α).mono (by linarith)
  have b_s6 : BoundedC2Ambient
      (fun x => ε * (fgVDNLinearWave (azimuthalShiftMap (-ε) x) μ ν - fgVDNLinearWave x μ ν))
      (C_G * ε ^ 2) := by
    have h := ((hG_lip ε hε_mem μ ν).2).const_mul ε
    exact h.mono (le_of_eq (by linear_combination C_G * he_sq))
  have b_tot := (((((b_s1.add b_s2).add b_s3).add b_s4).add b_s5).add b_s6).mono (by
    have h1 : C_J ≤ C_J ^ 2 := by nlinarith
    have h2 : (1 + M_JX) * C_J ≤ (1 + M_JX) * C_J ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : C_G * C_J ≤ C_G * C_J ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : C_G ≤ C_J ^ 2 * C_G := by
      have : 1 ≤ C_J ^ 2 := by nlinarith
      simpa using mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ C_G)
    have hcoef :
        64 * M_JX ^ 2 + 64 * C_J ^ 2 + 64 * (1 + M_JX) * C_J +
          256 * C_J ^ 2 * C_G + 64 * C_G * C_J + C_G ≤ C_B := by
      dsimp [C_B]
      have : 0 ≤ M_JX ^ 2 := by positivity
      have : 0 ≤ C_J ^ 2 := by positivity
      have : 0 ≤ C_J ^ 2 * M_JX := by positivity
      have : 0 ≤ C_J ^ 2 * C_G := by positivity
      linarith
    calc 64 * M_JX ^ 2 * ε ^ 2 + 64 * C_J ^ 2 * ε ^ 2 +
          64 * (1 + M_JX) * C_J * ε ^ 2 + 256 * C_J ^ 2 * C_G * ε ^ 2 +
          64 * C_G * C_J * ε ^ 2 + C_G * ε ^ 2
        = (64 * M_JX ^ 2 + 64 * C_J ^ 2 + 64 * (1 + M_JX) * C_J +
            256 * C_J ^ 2 * C_G + 64 * C_G * C_J + C_G) * ε ^ 2 := by ring
      _ ≤ C_B * ε ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ε))
  exact BoundedC2WithinFn.of_ambient
    (b_tot.congr_spatialNonzero fun x _ => pullbackMetric_vdnSeed_sub_fgModel_decomp ε μ ν x)

/-- **Quantitative Finite-`ε` Azimuthal Diffeomorphism Pullback `C²(W₁)` Approximation**:
there exists a uniform constant `C_pull ≥ 1` such that for every `ε ∈ [-1, 1]`, every `C²`
metric `g` on `SelfSimilarDoubleCone`, and every `B ≥ 0`, if
`BoundedC2WithinOnUnitSlice (fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)) B`,
then `pullbackMetric (azimuthalShiftMap (-ε)) g` lies within intrinsic `C²(W₁)` distance
`C_pull * B + C_pull * ε ^ 2` of `minkowskiMetric + ε • fgAxialQuadrupoleWave`. -/
theorem azimuthalPullback_c2_approx :
    ∃ C_pull : ℝ, 1 ≤ C_pull ∧
      ∀ ε ∈ Set.Icc (-1 : ℝ) 1,
      ∀ (g : Spacetime4 → MetricTensor4),
        (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone) →
      ∀ {B : ℝ},
        BoundedC2WithinOnUnitSlice
          (fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)) B →
        BoundedC2WithinOnUnitSlice
          (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x -
            (minkowskiMetric + ε • fgAxialQuadrupoleWave x))
          (C_pull * B + C_pull * ε ^ 2) := by
  obtain ⟨C_J, hCJ_ge, hJ_approx⟩ := exists_jacobianMat_azimuthalShiftMap_c2_approx
  obtain ⟨C_B, hCB_nn, hPieceB⟩ :=
    exists_pullbackMetric_vdnSeed_sub_fgModel_c2_bound hCJ_ge hJ_approx
  let C_A : ℝ := 6144 * C_J ^ 4
  let C_pull : ℝ := C_A + C_B
  have hCA_ge : 1 ≤ C_A := by
    have hCJ2 : 1 ≤ C_J ^ 2 := by nlinarith
    dsimp [C_A]; nlinarith
  refine ⟨C_pull, by dsimp [C_pull]; linarith, fun ε hε_mem g hgC2 B hRB => ?_⟩
  have hB_nn : 0 ≤ B :=
    le_trans (abs_nonneg _) (hRB _ samplePoint_mem_unitRadiusDoubleConeSlice 0 0).1
  let R : Spacetime4 → MetricTensor4 :=
    fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z)
  have hR_fn : ∀ α β : Fin 4, BoundedC2WithinFn (fun z => R z α β) B := by
    intro α β
    have hG_c2 : ContDiffOn ℝ 2 (fun z => fgVDNLinearWave z α β) SelfSimilarDoubleCone :=
      fun z hz => (contDiffAt_fgVDNLinearWave_entry 2 α β
        (selfSimilarDoubleCone_subset_spatialNonzero hz)).contDiffWithinAt
    have hRC2 : ContDiffOn ℝ 2 (fun z => R z α β) SelfSimilarDoubleCone :=
      (hgC2 α β).sub (contDiffOn_const.add (contDiffOn_const.mul hG_c2))
    exact ⟨hRC2, fun x hx => hRB x hx α β⟩
  have hPieceA : ∀ μ ν : Fin 4,
      BoundedC2WithinFn (fun x => pullbackMetric (azimuthalShiftMap (-ε)) R x μ ν)
        (C_A * B) := by
    intro μ ν
    have hJ0 : ∀ α κ : Fin 4,
        BoundedC2Ambient (fun x => jacobianMat (azimuthalShiftMap (-ε)) x α κ) C_J :=
      fun α κ => (hJ_approx ε hε_mem α κ).1
    have hrew : (fun x => pullbackMetric (azimuthalShiftMap (-ε)) R x μ ν) =
        fun x => ∑ β : Fin 4, ∑ α : Fin 4,
          (jacobianMat (azimuthalShiftMap (-ε)) x α μ *
            R (azimuthalShiftMap (-ε) x) α β) *
          jacobianMat (azimuthalShiftMap (-ε)) x β ν := by
      funext x
      simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]
    rw [hrew]
    have hterm : ∀ β α : Fin 4,
        BoundedC2WithinFn
          (fun x => (jacobianMat (azimuthalShiftMap (-ε)) x α μ *
            R (azimuthalShiftMap (-ε) x) α β) *
            jacobianMat (azimuthalShiftMap (-ε)) x β ν)
          (384 * C_J ^ 4 * B) := by
      intro β α
      have hcomp := (hR_fn α β).comp_azimuthalShiftMap hCJ_ge hJ0
      have hm1 := (BoundedC2WithinFn.of_ambient (hJ0 α μ)).mul hcomp
      have hm2 := hm1.mul (BoundedC2WithinFn.of_ambient (hJ0 β ν))
      exact hm2.mono (by linarith)
    have hsum := BoundedC2WithinFn.fin4_sum fun β =>
      BoundedC2WithinFn.fin4_sum fun α => hterm β α
    exact hsum.mono (by dsimp [C_A]; linarith)
  have hCombined : ∀ μ ν : Fin 4,
      BoundedC2WithinFn
        (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x μ ν -
          (minkowskiMetric + ε • fgAxialQuadrupoleWave x) μ ν)
        (C_pull * B + C_pull * ε ^ 2) := by
    intro μ ν
    have hdecomp : (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x μ ν -
        (minkowskiMetric + ε • fgAxialQuadrupoleWave x) μ ν) =
        fun x => pullbackMetric (azimuthalShiftMap (-ε)) R x μ ν +
          (pullbackMetric (azimuthalShiftMap (-ε))
            (fun z => minkowskiMetric + ε • fgVDNLinearWave z) x μ ν -
            (minkowskiMetric + ε • fgAxialQuadrupoleWave x) μ ν) := by
      funext x
      dsimp [R]
      simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four]
      ring
    rw [hdecomp]
    refine ((hPieceA μ ν).add (hPieceB ε hε_mem μ ν)).mono ?_
    have p1 : C_A * B ≤ C_pull * B :=
      mul_le_mul_of_nonneg_right (by dsimp [C_pull]; linarith) hB_nn
    have p2 : C_B * ε ^ 2 ≤ C_pull * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [C_pull]; linarith) (sq_nonneg ε)
    linarith
  intro x hx μ ν
  exact (hCombined μ ν).2 x hx

/-- **Quantitative Finite-`ε` Bi-Cone Non-Existence Around the `v`-Shift Double-Null Seed Model**:
there exist constants `δ_vDN > 0` and `ε_vDN > 0` such that for every `ε` with
`0 < |ε| < ε_vDN`, **no** `C²` `(1, 3)`-Lorentzian self-similar 4D Einstein vacuum metric `g`
on `SelfSimilarDoubleCone` can lie within intrinsic `C²(W₁)` distance
`δ_vDN * |ε| ^ (3 / 2)` of `minkowskiMetric + ε • fgVDNLinearWave`. -/
theorem biConeVDNLinearFiniteEpsObstruction :
    ∃ (δ_vDN ε_vDN : ℝ), 0 < δ_vDN ∧ 0 < ε_vDN ∧
      ∀ (ε : ℝ), 0 < |ε| → |ε| < ε_vDN →
      ∀ (g : Spacetime4 → MetricTensor4),
        (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone) →
        IsSelfSimilarVacuumMetric g SelfSimilarDoubleCone →
        BoundedC2WithinOnUnitSlice
          (fun z => g z - (minkowskiMetric + ε • fgVDNLinearWave z))
          (δ_vDN * |ε| ^ ((3 : ℝ) / 2)) →
        False := by
  obtain ⟨δ_star, ε_star, hδs_pos, hεs_pos, hObs⟩ := biConeFeffermanGrahamFiniteEpsObstruction
  obtain ⟨C_pull, hCp_ge, hPull⟩ := azimuthalPullback_c2_approx
  have hCp_pos : 0 < C_pull := lt_of_lt_of_le zero_lt_one hCp_ge
  let δ_eff : ℝ := min δ_star (1 / 2 : ℝ)
  have hδeff_pos : 0 < δ_eff := lt_min hδs_pos (by norm_num)
  let δ_vDN : ℝ := δ_eff / (2 * C_pull)
  have hδv_pos : 0 < δ_vDN := div_pos hδeff_pos (by positivity)
  let ε_vDN : ℝ := min 1 (min ε_star (δ_vDN ^ 2))
  have hεv_pos : 0 < ε_vDN :=
    lt_min zero_lt_one (lt_min hεs_pos (sq_pos_of_pos hδv_pos))
  refine ⟨δ_vDN, ε_vDN, hδv_pos, hεv_pos, ?_⟩
  intro ε hε_abs_pos hε_lt g hgC2 hgVac hRem
  have hε_lt_one : |ε| < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_star : |ε| < ε_star :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_sq : |ε| < δ_vDN ^ 2 :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_mem : ε ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt hε_lt_one)
  have hPullRem := hPull ε hε_mem g hgC2 hRem
  -- Bound C_pull * (δ_vDN * |ε|^(3/2)) + C_pull * ε^2 ≤ δ_eff * |ε|^(3/2):
  have ha32_pos : 0 < |ε| ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε_abs_pos _
  have hsqrt_lt : Real.sqrt |ε| < δ_vDN := by
    calc Real.sqrt |ε| < Real.sqrt (δ_vDN ^ 2) :=
          Real.sqrt_lt_sqrt (le_of_lt hε_abs_pos) hε_lt_sq
      _ = δ_vDN := Real.sqrt_sq (le_of_lt hδv_pos)
  have heps_sq_rpow : ε ^ 2 = Real.sqrt |ε| * |ε| ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε_abs_pos]
    norm_num
  have hbound_eff :
      C_pull * (δ_vDN * |ε| ^ ((3 : ℝ) / 2)) + C_pull * ε ^ 2 ≤
        δ_eff * |ε| ^ ((3 : ℝ) / 2) := by
    have p1 : C_pull * (δ_vDN * |ε| ^ ((3 : ℝ) / 2)) =
        (δ_eff / 2) * |ε| ^ ((3 : ℝ) / 2) := by
      dsimp [δ_vDN]
      field_simp [ne_of_gt hCp_pos]
    have p2 : C_pull * ε ^ 2 ≤ (δ_eff / 2) * |ε| ^ ((3 : ℝ) / 2) := by
      rw [heps_sq_rpow]
      calc C_pull * (Real.sqrt |ε| * |ε| ^ ((3 : ℝ) / 2))
          = (C_pull * Real.sqrt |ε|) * |ε| ^ ((3 : ℝ) / 2) := by ring
        _ ≤ (C_pull * δ_vDN) * |ε| ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_of_lt hsqrt_lt) (le_of_lt hCp_pos))
              (le_of_lt ha32_pos)
        _ = (δ_eff / 2) * |ε| ^ ((3 : ℝ) / 2) := by
            dsimp [δ_vDN]; field_simp [ne_of_gt hCp_pos]
    linarith
  have hbound_star :
      C_pull * (δ_vDN * |ε| ^ ((3 : ℝ) / 2)) + C_pull * ε ^ 2 ≤
        δ_star * |ε| ^ ((3 : ℝ) / 2) :=
    le_trans hbound_eff
      (mul_le_mul_of_nonneg_right (min_le_left δ_star (1 / 2 : ℝ)) (le_of_lt ha32_pos))
  have hPullStar : BoundedC2WithinOnUnitSlice
      (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x -
        (minkowskiMetric + ε • fgAxialQuadrupoleWave x))
      (δ_star * |ε| ^ ((3 : ℝ) / 2)) := by
    intro x hx μ ν
    rcases hPullRem x hx μ ν with ⟨b0, b1, b2⟩
    exact ⟨le_trans b0 hbound_star, fun κ => le_trans (b1 κ) hbound_star,
      fun κ τ => le_trans (b2 κ τ) hbound_star⟩
  -- Verify pullbackMetric (azimuthalShiftMap (-ε)) g y 0 0 < 0 on UnitRadiusDoubleConeSlice:
  have htime : ∀ y ∈ UnitRadiusDoubleConeSlice,
      pullbackMetric (azimuthalShiftMap (-ε)) g y 0 0 < 0 := by
    intro y hy
    have h00 := le_trans (hPullRem y hy 0 0).1 hbound_eff
    have hfg00 : fgAxialQuadrupoleWave y 0 0 = 0 := by
      simp [fgAxialQuadrupoleWave, azimuthalKillingVec]
    have ha32_le_one : |ε| ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hε_abs_pos) (le_of_lt hε_lt_one) (by norm_num)
    have hδeff_le : δ_eff * |ε| ^ ((3 : ℝ) / 2) ≤ (1 / 2 : ℝ) := by
      calc δ_eff * |ε| ^ ((3 : ℝ) / 2) ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul (min_le_right δ_star (1 / 2 : ℝ)) ha32_le_one
              (le_of_lt ha32_pos) (by norm_num)
        _ = (1 / 2 : ℝ) := mul_one _
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hfg00, mul_zero, add_zero, minkowskiMetric, Matrix.diagonal_apply_eq] at h00
    have hup := (abs_le.mp (le_trans h00 hδeff_le)).2
    have hmink00 : (![(-1 : ℝ), 1, 1, 1] : Fin 4 → ℝ) 0 = -1 := rfl
    rw [hmink00] at hup
    linarith
  exact hObs ε hε_abs_pos hε_lt_star
    (pullbackMetric (azimuthalShiftMap (-ε)) g)
    (contDiffOn_two_pullbackMetric_azimuthalShiftMap ε hgC2)
    (isSelfSimilarVacuumMetric_azimuthalPullback ε g hgC2 hgVac htime)
    hPullStar

end

end TruthMines.SelfSimilarVacuumTwist
