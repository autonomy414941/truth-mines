import TruthMines.SelfSimilarVacuumTwist.FiniteEpsObstruction

/-!
# Global Finite-`ε` Azimuthal Diffeomorphism Pullback and `v`-Shift Double-Null Seed Model

This module constructs the global smooth `K`-equivariant azimuthal diffeomorphism
`azimuthalShiftMap ε : Spacetime4 → Spacetime4` (`Ψ_ε`) on `{r > 0} = ℝ × (ℝ³ \ {0})`, proves
diffeomorphism covariance of `IsSelfSimilarVacuumMetric` (including domain-intrinsic 4D Christoffel,
Riemann, and Ricci curvature transformation laws up to the null boundaries `{t = ±r}` of
`SelfSimilarDoubleCone`), defines the smooth global linearized `v`-shift double-null seed wave
`fgVDNLinearWave = fgAxialQuadrupoleWave + L_{X_vDN} η`, and establishes the quantitative finite-`ε`
`C²(W₁)` pullback approximation `azimuthalPullback_c2_approx` together with
`biConeVDNLinearFiniteEpsObstruction`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Interior-to-Boundary Density, Compactness of `W₁`, and Smoothness on `{r > 0}` -/

/-- Open domain `{x ∈ ℝ⁴ | r(x)² > 0}` complementing the spatial origin `{x₁ = x₂ = x₃ = 0}`.
Every point of `SelfSimilarDoubleCone` (including both boundary light cones `{t = ±r, r > 0}`)
lies strictly inside `SpatialNonzero`. -/
def SpatialNonzero : Set Spacetime4 :=
  {x | 0 < spatialRadiusSq x}

theorem isOpen_spatialNonzero : IsOpen SpatialNonzero := by
  have hcont : Continuous spatialRadiusSq := by
    unfold spatialRadiusSq
    fun_prop
  exact isOpen_lt continuous_const hcont

theorem selfSimilarDoubleCone_subset_spatialNonzero :
    SelfSimilarDoubleCone ⊆ SpatialNonzero :=
  fun _ hx => hx.1

theorem spatialNonzero_mem_nhds {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    SpatialNonzero ∈ 𝓝 x :=
  isOpen_spatialNonzero.mem_nhds hx

theorem isCompact_unitRadiusDoubleConeSlice : IsCompact UnitRadiusDoubleConeSlice := by
  have hsub : UnitRadiusDoubleConeSlice ⊆ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    rw [Set.mem_Icc]
    have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hx.1
    have ht : |x 0| ≤ 1 := hx.2
    fin_cases i <;> dsimp
    · exact abs_le.mp ht
    · constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    · constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    · constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed UnitRadiusDoubleConeSlice := by
    have hc1 : Continuous spatialRadiusSq := by unfold spatialRadiusSq; fun_prop
    have hc2 : Continuous (fun x : Spacetime4 => |x 0|) := by fun_prop
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_le hc2 continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Every point `x ∈ SelfSimilarDoubleCone` is the limit of a sequence in
`SelfSimilarDoubleConeInterior` obtained by scaling `x₀` by `1 - 1 / (n + 2)`. Consequently any two
functions `ContinuousOn · SelfSimilarDoubleCone` that agree on `SelfSimilarDoubleConeInterior`
agree on the entire closed double-cone wedge `SelfSimilarDoubleCone`. -/
theorem eqOn_selfSimilarDoubleCone_of_interior {f g : Spacetime4 → ℝ}
    (hf : ContinuousOn f SelfSimilarDoubleCone)
    (hg : ContinuousOn g SelfSimilarDoubleCone)
    (hfg : ∀ y ∈ SelfSimilarDoubleConeInterior, f y = g y) :
    ∀ x ∈ SelfSimilarDoubleCone, f x = g x := by
  intro x hx
  let seq : ℕ → Spacetime4 := fun n i =>
    if i = 0 then (1 - 1 / ((n : ℝ) + 2)) * x 0 else x i
  have hseq_r2 : ∀ n : ℕ, spatialRadiusSq (seq n) = spatialRadiusSq x := by
    intro n
    simp [spatialRadiusSq, seq]
  have hseq_int : ∀ n : ℕ, seq n ∈ SelfSimilarDoubleConeInterior := by
    intro n
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hc_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_iff₀ hn2]
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hc_sq_lt : (1 - 1 / ((n : ℝ) + 2)) ^ 2 < 1 := by
      nlinarith
    refine ⟨?_, ?_⟩
    · change 0 < spatialRadiusSq (seq n)
      rw [hseq_r2]; exact hx.1
    · change (seq n 0) ^ 2 < spatialRadiusSq (seq n)
      rw [hseq_r2]
      have h0 : seq n 0 = (1 - 1 / ((n : ℝ) + 2)) * x 0 := by simp [seq]
      rw [h0]
      have hx0_le : x 0 ^ 2 ≤ spatialRadiusSq x := hx.2
      have hr_pos : 0 < spatialRadiusSq x := hx.1
      nlinarith
  have hseq_mem : ∀ n : ℕ, seq n ∈ SelfSimilarDoubleCone :=
    fun n => selfSimilarDoubleConeInterior_subset (hseq_int n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seq]
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.mul tendsto_const_nhds
    · simp [seq]
    · simp [seq]
    · simp [seq]
  have hseq_nhdsW : Tendsto seq atTop (𝓝[SelfSimilarDoubleCone] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
      (Eventually.of_forall hseq_mem)
  have hlim_f : Tendsto (f ∘ seq) atTop (𝓝 (f x)) :=
    (hf x hx).tendsto.comp hseq_nhdsW
  have hlim_g : Tendsto (g ∘ seq) atTop (𝓝 (g x)) :=
    (hg x hx).tendsto.comp hseq_nhdsW
  have hfeqg : f ∘ seq = g ∘ seq := by
    funext n
    exact hfg (seq n) (hseq_int n)
  rw [hfeqg] at hlim_f
  exact tendsto_nhds_unique hlim_f hlim_g

theorem contDiffAt_spatialRadiusSq (n : WithTop ℕ∞) (x : Spacetime4) :
    ContDiffAt ℝ n spatialRadiusSq x := by
  have h : ContDiff ℝ n spatialRadiusSq := by
    unfold spatialRadiusSq
    fun_prop
  exact h.contDiffAt

theorem contDiffAt_spatialRadius (n : WithTop ℕ∞) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n spatialRadius x := by
  unfold spatialRadius
  exact (Real.contDiffAt_sqrt (ne_of_gt hx)).comp x (contDiffAt_spatialRadiusSq n x)

/-! ## Part 2: Smooth Global Cartesian `v`-Shift Angle and Azimuthal Diffeomorphism `Ψ_ε` -/

/-- Global Cartesian representation of Shlapentokh-Rothman's `K`-homogeneous azimuthal shift angle
`Φ_vDN(x) = (t + r) (5 r² - 2 t r - t²) x₃ / (2 r⁴)` (`C^∞` on `ℝ⁴ \ {r = 0}`, including the entire
symmetry axis `x₁ = x₂ = 0`, and vanishing identically on the incoming null cone `{t = -r}`). -/
noncomputable def fgVShiftCartesianAngle (x : Spacetime4) : ℝ :=
  (x 0 + spatialRadius x) *
    (5 * spatialRadiusSq x - 2 * x 0 * spatialRadius x - x 0 ^ 2) * x 3 /
    (2 * spatialRadiusSq x ^ 2)

theorem fgVShiftCartesianAngle_incomingCone {x : Spacetime4}
    (hx : x 0 = -spatialRadius x) :
    fgVShiftCartesianAngle x = 0 := by
  simp [fgVShiftCartesianAngle, hx]

theorem fgVShiftCartesianAngle_smul {c : ℝ} (hc : 0 < c) (x : Spacetime4) :
    fgVShiftCartesianAngle (c • x) = fgVShiftCartesianAngle x := by
  have hr2_smul : spatialRadiusSq (c • x) = c ^ 2 * spatialRadiusSq x := by
    unfold spatialRadiusSq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  by_cases hr : spatialRadiusSq x = 0
  · have hr' : spatialRadiusSq (c • x) = 0 := by rw [hr2_smul, hr, mul_zero]
    simp [fgVShiftCartesianAngle, hr, hr']
  · have hc_ne : c ≠ 0 := ne_of_gt hc
    have hc4_ne : c ^ 4 ≠ 0 := pow_ne_zero 4 hc_ne
    unfold fgVShiftCartesianAngle
    rw [hr2_smul, spatialRadius_smul_pos hc x]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hnum :
        (c * x 0 + c * spatialRadius x) *
          (5 * (c ^ 2 * spatialRadiusSq x) - 2 * (c * x 0) * (c * spatialRadius x) -
            (c * x 0) ^ 2) * (c * x 3) =
        c ^ 4 * ((x 0 + spatialRadius x) *
          (5 * spatialRadiusSq x - 2 * x 0 * spatialRadius x - x 0 ^ 2) * x 3) := by
      ring
    have hden : 2 * (c ^ 2 * spatialRadiusSq x) ^ 2 = c ^ 4 * (2 * spatialRadiusSq x ^ 2) := by
      ring
    rw [hnum, hden, mul_div_mul_left _ _ hc4_ne]

theorem contDiffAt_fgVShiftCartesianAngle (n : WithTop ℕ∞) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n fgVShiftCartesianAngle x := by
  unfold fgVShiftCartesianAngle
  have hc : ∀ i : Fin 4, ContDiffAt ℝ n (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ n spatialRadiusSq x := contDiffAt_spatialRadiusSq n x
  have hr : ContDiffAt ℝ n spatialRadius x := contDiffAt_spatialRadius n hx
  have hden_ne : 2 * spatialRadiusSq x ^ 2 ≠ 0 := by
    have : 0 < spatialRadiusSq x := hx
    positivity
  have hnum : ContDiffAt ℝ n
      (fun y : Spacetime4 =>
        (y 0 + spatialRadius y) *
          (5 * spatialRadiusSq y - 2 * y 0 * spatialRadius y - y 0 ^ 2) * y 3) x :=
    (((hc 0).add hr).mul
      (((contDiffAt_const.mul hr2).sub ((contDiffAt_const.mul (hc 0)).mul hr)).sub
        ((hc 0).pow 2))).mul (hc 3)
  have hden : ContDiffAt ℝ n (fun y : Spacetime4 => 2 * spatialRadiusSq y ^ 2) x :=
    contDiffAt_const.mul (hr2.pow 2)
  exact hnum.div hden hden_ne

/-- Global `C^∞` `K`-equivariant azimuthal diffeomorphism `Ψ_ε : ℝ⁴ → ℝ⁴` rotating `(x₁, x₂)` by
angle `ε · fgVShiftCartesianAngle(x)`. -/
noncomputable def azimuthalShiftMap (ε : ℝ) (x : Spacetime4) : Spacetime4 :=
  let θ := ε * fgVShiftCartesianAngle x
  ![x 0,
    x 1 * Real.cos θ - x 2 * Real.sin θ,
    x 1 * Real.sin θ + x 2 * Real.cos θ,
    x 3]

@[simp] theorem azimuthalShiftMap_zero_coord (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε x 0 = x 0 := rfl

@[simp] theorem azimuthalShiftMap_one_coord (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε x 1 =
      x 1 * Real.cos (ε * fgVShiftCartesianAngle x) -
        x 2 * Real.sin (ε * fgVShiftCartesianAngle x) := rfl

@[simp] theorem azimuthalShiftMap_two_coord (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε x 2 =
      x 1 * Real.sin (ε * fgVShiftCartesianAngle x) +
        x 2 * Real.cos (ε * fgVShiftCartesianAngle x) := rfl

@[simp] theorem azimuthalShiftMap_three_coord (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε x 3 = x 3 := rfl

theorem spatialRadiusSq_azimuthalShiftMap (ε : ℝ) (x : Spacetime4) :
    spatialRadiusSq (azimuthalShiftMap ε x) = spatialRadiusSq x := by
  unfold spatialRadiusSq
  rw [azimuthalShiftMap_one_coord, azimuthalShiftMap_two_coord, azimuthalShiftMap_three_coord]
  have hcs := Real.cos_sq_add_sin_sq (ε * fgVShiftCartesianAngle x)
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * hcs

theorem spatialRadius_azimuthalShiftMap (ε : ℝ) (x : Spacetime4) :
    spatialRadius (azimuthalShiftMap ε x) = spatialRadius x := by
  simp [spatialRadius, spatialRadiusSq_azimuthalShiftMap]

theorem fgVShiftCartesianAngle_azimuthalShiftMap (ε : ℝ) (x : Spacetime4) :
    fgVShiftCartesianAngle (azimuthalShiftMap ε x) = fgVShiftCartesianAngle x := by
  simp [fgVShiftCartesianAngle, spatialRadiusSq_azimuthalShiftMap,
    spatialRadius_azimuthalShiftMap]

theorem azimuthalShiftMap_add (ε₁ ε₂ : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε₁ (azimuthalShiftMap ε₂ x) = azimuthalShiftMap (ε₁ + ε₂) x := by
  ext i
  have hφ := fgVShiftCartesianAngle_azimuthalShiftMap ε₂ x
  have hsum : (ε₁ + ε₂) * fgVShiftCartesianAngle x =
      ε₁ * fgVShiftCartesianAngle x + ε₂ * fgVShiftCartesianAngle x := by ring
  fin_cases i
  · rfl
  · change azimuthalShiftMap ε₁ (azimuthalShiftMap ε₂ x) 1 = azimuthalShiftMap (ε₁ + ε₂) x 1
    rw [azimuthalShiftMap_one_coord, azimuthalShiftMap_one_coord, hφ,
      azimuthalShiftMap_one_coord, azimuthalShiftMap_two_coord, hsum,
      Real.cos_add, Real.sin_add]
    ring
  · change azimuthalShiftMap ε₁ (azimuthalShiftMap ε₂ x) 2 = azimuthalShiftMap (ε₁ + ε₂) x 2
    rw [azimuthalShiftMap_two_coord, azimuthalShiftMap_two_coord, hφ,
      azimuthalShiftMap_one_coord, azimuthalShiftMap_two_coord, hsum,
      Real.sin_add, Real.cos_add]
    ring
  · rfl

theorem azimuthalShiftMap_zero (x : Spacetime4) :
    azimuthalShiftMap 0 x = x := by
  ext i
  fin_cases i <;> simp [azimuthalShiftMap]

theorem azimuthalShiftMap_neg_left (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap (-ε) (azimuthalShiftMap ε x) = x := by
  rw [azimuthalShiftMap_add, neg_add_cancel, azimuthalShiftMap_zero]

theorem azimuthalShiftMap_neg_right (ε : ℝ) (x : Spacetime4) :
    azimuthalShiftMap ε (azimuthalShiftMap (-ε) x) = x := by
  rw [azimuthalShiftMap_add, add_neg_cancel, azimuthalShiftMap_zero]

theorem azimuthalShiftMap_smul (ε : ℝ) {c : ℝ} (hc : 0 < c) (x : Spacetime4) :
    azimuthalShiftMap ε (c • x) = c • azimuthalShiftMap ε x := by
  ext i
  have hφ := fgVShiftCartesianAngle_smul hc x
  fin_cases i <;>
    simp [azimuthalShiftMap, hφ] <;> ring

theorem azimuthalShiftMap_mem_spatialNonzero (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    azimuthalShiftMap ε x ∈ SpatialNonzero := by
  change 0 < spatialRadiusSq (azimuthalShiftMap ε x)
  rw [spatialRadiusSq_azimuthalShiftMap]
  exact hx

theorem azimuthalShiftMap_mem_selfSimilarDoubleCone (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    azimuthalShiftMap ε x ∈ SelfSimilarDoubleCone := by
  refine ⟨?_, ?_⟩
  · rw [spatialRadiusSq_azimuthalShiftMap]; exact hx.1
  · change (azimuthalShiftMap ε x 0) ^ 2 ≤ spatialRadiusSq (azimuthalShiftMap ε x)
    rw [azimuthalShiftMap_zero_coord, spatialRadiusSq_azimuthalShiftMap]; exact hx.2

theorem azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleConeInterior) :
    azimuthalShiftMap ε x ∈ SelfSimilarDoubleConeInterior := by
  refine ⟨?_, ?_⟩
  · change 0 < spatialRadiusSq (azimuthalShiftMap ε x)
    rw [spatialRadiusSq_azimuthalShiftMap]; exact hx.1
  · change (azimuthalShiftMap ε x 0) ^ 2 < spatialRadiusSq (azimuthalShiftMap ε x)
    rw [azimuthalShiftMap_zero_coord, spatialRadiusSq_azimuthalShiftMap]; exact hx.2

theorem azimuthalShiftMap_mem_unitRadiusDoubleConeSlice (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) :
    azimuthalShiftMap ε x ∈ UnitRadiusDoubleConeSlice := by
  refine ⟨?_, ?_⟩
  · rw [spatialRadiusSq_azimuthalShiftMap]; exact hx.1
  · change |azimuthalShiftMap ε x 0| ≤ 1
    rw [azimuthalShiftMap_zero_coord]; exact hx.2

theorem contDiffAt_azimuthalShiftMap_coord (ε : ℝ) (n : WithTop ℕ∞) (μ : Fin 4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n (fun y => azimuthalShiftMap ε y μ) x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ n (fun y : Spacetime4 => y i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt
  have hθ : ContDiffAt ℝ n (fun y => ε * fgVShiftCartesianAngle y) x :=
    contDiffAt_const.mul (contDiffAt_fgVShiftCartesianAngle n hx)
  have hcos : ContDiffAt ℝ n (fun y => Real.cos (ε * fgVShiftCartesianAngle y)) x :=
    Real.contDiff_cos.contDiffAt.comp x hθ
  have hsin : ContDiffAt ℝ n (fun y => Real.sin (ε * fgVShiftCartesianAngle y)) x :=
    Real.contDiff_sin.contDiffAt.comp x hθ
  fin_cases μ
  · exact hc 0
  · exact ((hc 1).mul hcos).sub ((hc 2).mul hsin)
  · exact ((hc 1).mul hsin).add ((hc 2).mul hcos)
  · exact hc 3

theorem contDiffAt_azimuthalShiftMap (ε : ℝ) (n : WithTop ℕ∞)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    ContDiffAt ℝ n (azimuthalShiftMap ε) x :=
  contDiffAt_pi.mpr fun μ => contDiffAt_azimuthalShiftMap_coord ε n μ hx

/-! ## Part 3: Diffeomorphism Pullback Covariance of Christoffel, Riemann, Ricci, and `L_K` -/

/-- Ambient Jacobian matrix `(J Φ x)_{αμ} = ∂_μ Φ^α(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
noncomputable def jacobianMat (Φ : Spacetime4 → Spacetime4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun α μ => partialDeriv (fun y => Φ y α) μ x

/-- Pullback `(Φ^* g)_x = (J Φ x)ᵀ · g(Φ x) · (J Φ x)` of a `(0, 2)` metric tensor field `g`. -/
noncomputable def pullbackMetric (Φ : Spacetime4 → Spacetime4)
    (g : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  (jacobianMat Φ x).transpose * g (Φ x) * jacobianMat Φ x

theorem pullbackMetric_isSymm (Φ : Spacetime4 → Spacetime4)
    (g : Spacetime4 → MetricTensor4) (x : Spacetime4)
    (hg : (g (Φ x)).IsSymm) :
    (pullbackMetric Φ g x).IsSymm := by
  unfold pullbackMetric Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hg.eq, Matrix.mul_assoc]

theorem spacetime4_eq_sum_single (v : Spacetime4) :
    v = ∑ α : Fin 4, v α • Pi.single α (1 : ℝ) := by
  ext β
  simp [Pi.single_apply]

theorem partialDeriv_comp {f : Spacetime4 → ℝ} {Φ : Spacetime4 → Spacetime4} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f (Φ x))
    (hΦ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => Φ y α) x) (μ : Fin 4) :
    partialDeriv (fun y => f (Φ y)) μ x =
      ∑ α : Fin 4, partialDeriv f α (Φ x) * jacobianMat Φ x α μ := by
  have hΦ_diff : DifferentiableAt ℝ Φ x := differentiableAt_pi.mpr hΦ
  have hcomp : HasFDerivAt (fun y => f (Φ y)) ((fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hf.hasFDerivAt.comp x hΦ_diff.hasFDerivAt
  rw [partialDeriv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv_coord : ∀ α : Fin 4,
      (fderiv ℝ Φ x (Pi.single μ 1)) α = jacobianMat Φ x α μ := by
    intro α
    have hproj : HasFDerivAt (fun y => Φ y α)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).comp (fderiv ℝ Φ x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).hasFDerivAt.comp x
        hΦ_diff.hasFDerivAt
    simp [jacobianMat, partialDeriv, hproj.fderiv]
  rw [spacetime4_eq_sum_single (fderiv ℝ Φ x (Pi.single μ 1)), map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, hv_coord α, smul_eq_mul, mul_comm]
  rfl

theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Spacetime4 → ℝ}
    {x : Spacetime4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (μ : Fin 4) :
    partialDeriv (fun y => ∑ i ∈ s, f i y) μ x =
      ∑ i ∈ s, partialDeriv (f i) μ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hrew, partialDeriv_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem jacobianMat_azimuthalShiftMap_mul_left (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    jacobianMat (azimuthalShiftMap (-ε)) (azimuthalShiftMap ε x) *
      jacobianMat (azimuthalShiftMap ε) x = 1 := by
  ext ν μ
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hy : azimuthalShiftMap ε x ∈ SpatialNonzero :=
    azimuthalShiftMap_mem_spatialNonzero ε hx
  have hf : DifferentiableAt ℝ (fun z => azimuthalShiftMap (-ε) z ν) (azimuthalShiftMap ε x) :=
    (contDiffAt_azimuthalShiftMap_coord (-ε) 1 ν hy).differentiableAt one_ne_zero
  have hΦ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => azimuthalShiftMap ε y α) x :=
    fun α => (contDiffAt_azimuthalShiftMap_coord ε 1 α hx).differentiableAt one_ne_zero
  have hcomp := partialDeriv_comp hf hΦ μ
  simp only [azimuthalShiftMap_neg_left, partialDeriv_coord] at hcomp
  simpa [jacobianMat, eq_comm] using hcomp.symm

theorem jacobianMat_azimuthalShiftMap_mul_right (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    jacobianMat (azimuthalShiftMap ε) x *
      jacobianMat (azimuthalShiftMap (-ε)) (azimuthalShiftMap ε x) = 1 := by
  have hy : azimuthalShiftMap ε x ∈ SpatialNonzero :=
    azimuthalShiftMap_mem_spatialNonzero ε hx
  have h := jacobianMat_azimuthalShiftMap_mul_left (-ε) hy
  simpa [neg_neg, azimuthalShiftMap_neg_left] using h

theorem pullbackMetric_azimuthalShiftMap_inv (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (hdet : IsUnit (g (azimuthalShiftMap (-ε) x)).det) :
    (pullbackMetric (azimuthalShiftMap (-ε)) g x)⁻¹ =
      jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) *
        (g (azimuthalShiftMap (-ε) x))⁻¹ *
        (jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)).transpose := by
  let J := jacobianMat (azimuthalShiftMap (-ε)) x
  let K := jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)
  let G := g (azimuthalShiftMap (-ε) x)
  have hJK : J * K = 1 := by
    have h := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx
    simpa [J, K, neg_neg] using h
  have hKJ : K * J = 1 := by
    have h := jacobianMat_azimuthalShiftMap_mul_left (-ε) hx
    simpa [J, K, neg_neg] using h
  have hJtKt : J.transpose * K.transpose = 1 := by
    rw [← Matrix.transpose_mul, hKJ, Matrix.transpose_one]
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  refine Matrix.inv_eq_right_inv ?_
  change (J.transpose * G * J) * (K * G⁻¹ * K.transpose) = 1
  calc (J.transpose * G * J) * (K * G⁻¹ * K.transpose)
      = J.transpose * G * (J * (K * (G⁻¹ * K.transpose))) := by simp only [Matrix.mul_assoc]
    _ = J.transpose * G * ((J * K) * (G⁻¹ * K.transpose)) := by simp only [Matrix.mul_assoc]
    _ = J.transpose * G * (G⁻¹ * K.transpose) := by rw [hJK, Matrix.one_mul]
    _ = J.transpose * ((G * G⁻¹) * K.transpose) := by simp only [Matrix.mul_assoc]
    _ = J.transpose * K.transpose := by rw [hGGinv, Matrix.one_mul]
    _ = 1 := hJtKt

theorem partialDeriv_jacobianMat_symm (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (α μ ν : Fin 4) :
    partialDeriv (fun y => jacobianMat (azimuthalShiftMap ε) y α ν) μ x =
      partialDeriv (fun y => jacobianMat (azimuthalShiftMap ε) y α μ) ν x := by
  dsimp [jacobianMat]
  exact partialDeriv_comm_of_contDiffAt (contDiffAt_azimuthalShiftMap_coord ε 2 α hx) ν μ

theorem partialDeriv_second_jacobianMat_symm (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (α μ ν δ : Fin 4) :
    partialDeriv (fun z => partialDeriv (fun y => jacobianMat (azimuthalShiftMap ε) y α ν) μ z) δ x =
      partialDeriv (fun z => partialDeriv (fun y => jacobianMat (azimuthalShiftMap ε) y α ν) δ z) μ x := by
  have hc2 : ContDiffAt ℝ 2 (fun y => jacobianMat (azimuthalShiftMap ε) y α ν) x := by
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single ν (1 : ℝ))
    have hc3 : ContDiffAt ℝ 3 (fun y => azimuthalShiftMap ε y α) x :=
      contDiffAt_azimuthalShiftMap_coord ε 3 α hx
    exact L.contDiff.contDiffAt.comp x (hc3.fderiv_right (m := 2) (by norm_num))
  exact partialDeriv_comm_of_contDiffAt hc2 μ δ

theorem differentiableAt_jacobianMat_entry (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (α μ : Fin 4) :
    DifferentiableAt ℝ (fun y => jacobianMat (azimuthalShiftMap ε) y α μ) x := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
  have hc2 : ContDiffAt ℝ 2 (fun y => azimuthalShiftMap ε y α) x :=
    contDiffAt_azimuthalShiftMap_coord ε 2 α hx
  exact L.differentiableAt.comp x ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem differentiableAt_partialDeriv_jacobianMat_entry (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (α μ ν : Fin 4) :
    DifferentiableAt ℝ
      (fun z => partialDeriv (fun y => jacobianMat (azimuthalShiftMap ε) y α μ) ν z) x := by
  let Lν : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single ν (1 : ℝ))
  let Lμ : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
  have hc3 : ContDiffAt ℝ 3 (fun y => azimuthalShiftMap ε y α) x :=
    contDiffAt_azimuthalShiftMap_coord ε 3 α hx
  have hj2 : ContDiffAt ℝ 2 (fun y => jacobianMat (azimuthalShiftMap ε) y α μ) x :=
    Lμ.contDiff.contDiffAt.comp x (hc3.fderiv_right (m := 2) (by norm_num))
  exact Lν.differentiableAt.comp x
    ((hj2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem partialDeriv_jacobianMat_inv (ε : ℝ) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (δ ρ γ : Fin 4) :
    partialDeriv
      (fun y => jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) y) ρ γ) δ x =
    -∑ σ : Fin 4, ∑ τ : Fin 4,
      jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) ρ σ *
        partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y σ τ) δ x *
        jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) τ γ := by
  let J : Spacetime4 → MetricTensor4 := jacobianMat (azimuthalShiftMap (-ε))
  let K : Spacetime4 → MetricTensor4 := fun y =>
    jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) y)
  have hJ_diff : ∀ σ τ : Fin 4, DifferentiableAt ℝ (fun y => J y σ τ) x :=
    fun σ τ => differentiableAt_jacobianMat_entry (-ε) hx σ τ
  have hK_raw_diff : ∀ ρ' σ : Fin 4,
      DifferentiableAt ℝ (fun z => jacobianMat (azimuthalShiftMap ε) z ρ' σ)
        (azimuthalShiftMap (-ε) x) :=
    fun ρ' σ => differentiableAt_jacobianMat_entry ε
      (azimuthalShiftMap_mem_spatialNonzero (-ε) hx) ρ' σ
  have hΨ_diff : DifferentiableAt ℝ (azimuthalShiftMap (-ε)) x :=
    (contDiffAt_azimuthalShiftMap (-ε) 1 hx).differentiableAt one_ne_zero
  have hK_diff : ∀ ρ' σ : Fin 4, DifferentiableAt ℝ (fun y => K y ρ' σ) x :=
    fun ρ' σ => (hK_raw_diff ρ' σ).comp x hΨ_diff
  have hprod : ∀ τ : Fin 4,
      partialDeriv (fun y => ∑ σ : Fin 4, K y ρ σ * J y σ τ) δ x = 0 := by
    intro τ
    have hev : (fun y => ∑ σ : Fin 4, K y ρ σ * J y σ τ) =ᶠ[𝓝 x]
        fun _ => ((1 : MetricTensor4) ρ τ) := by
      filter_upwards [spatialNonzero_mem_nhds hx] with y hy
      have hmul := congrArg (fun M => M ρ τ) (jacobianMat_azimuthalShiftMap_mul_left (-ε) hy)
      simpa [K, J, neg_neg, Matrix.mul_apply] using hmul
    rw [partialDeriv, hev.fderiv_eq]
    simp
  have hexp : ∀ τ : Fin 4,
      (∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * J x σ τ) +
        (∑ σ : Fin 4, K x ρ σ * partialDeriv (fun y => J y σ τ) δ x) = 0 := by
    intro τ
    have h0 := hprod τ
    rw [partialDeriv_finset_sum Finset.univ
      (fun σ _ => (hK_diff ρ σ).fun_mul (hJ_diff σ τ)) δ] at h0
    have h1 : (∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ * J y σ τ) δ x) =
        (∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * J x σ τ) +
          (∑ σ : Fin 4, K x ρ σ * partialDeriv (fun y => J y σ τ) δ x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact partialDeriv_mul (hK_diff ρ σ) (hJ_diff σ τ) δ
    linarith
  have hJK : J x * K x = 1 := by
    have h := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx
    simpa [J, K, neg_neg] using h
  have hsum_zero :
      ∑ τ : Fin 4, ((∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * J x σ τ) +
        (∑ σ : Fin 4, K x ρ σ * partialDeriv (fun y => J y σ τ) δ x)) * K x τ γ = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [hexp τ, zero_mul]
  have hfirst :
      (∑ τ : Fin 4, (∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * J x σ τ) * K x τ γ) =
        partialDeriv (fun y => K y ρ γ) δ x := by
    calc (∑ τ : Fin 4, (∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * J x σ τ) * K x τ γ)
        = ∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x *
            (∑ τ : Fin 4, J x σ τ * K x τ γ) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]
      _ = ∑ σ : Fin 4, partialDeriv (fun y => K y ρ σ) δ x * ((1 : MetricTensor4) σ γ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hentry := congrArg (fun M => M σ γ) hJK
          simpa [Matrix.mul_apply] using congrArg (partialDeriv (fun y => K y ρ σ) δ x * ·) hentry
      _ = partialDeriv (fun y => K y ρ γ) δ x := by simp [Matrix.one_apply]
  have hsecond :
      (∑ τ : Fin 4, (∑ σ : Fin 4, K x ρ σ * partialDeriv (fun y => J y σ τ) δ x) * K x τ γ) =
        ∑ σ : Fin 4, ∑ τ : Fin 4,
          K x ρ σ * partialDeriv (fun y => J y σ τ) δ x * K x τ γ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul]
  simp_rw [add_mul] at hsum_zero
  rw [Finset.sum_add_distrib, hfirst, hsecond] at hsum_zero
  dsimp [K, J] at hsum_zero
  linarith

theorem christoffel_symm {g : Spacetime4 → MetricTensor4} {z : Spacetime4}
    (hSymm : ∀ᶠ y in 𝓝 z, (g y).IsSymm) (γ α β : Fin 4) :
    christoffel g z γ α β = christoffel g z γ β α := by
  have heq : (fun y => g y α β) =ᶠ[𝓝 z] (fun y => g y β α) := by
    filter_upwards [hSymm] with y hy
    exact congrArg (fun M => M β α) hy.eq
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun δ _ => ?_
  have hd : partialDeriv (fun y => g y α β) δ z = partialDeriv (fun y => g y β α) δ z := by
    rw [partialDeriv, partialDeriv, heq.fderiv_eq]
  rw [hd]
  ring

theorem partialDeriv_pullbackMetric_entry (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g z α β) (azimuthalShiftMap (-ε) x))
    (δ ν μ : Fin 4) :
    partialDeriv (fun y => pullbackMetric (azimuthalShiftMap (-ε)) g y δ ν) μ x =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α δ) μ x *
            g (azimuthalShiftMap (-ε) x) α β *
            jacobianMat (azimuthalShiftMap (-ε)) x β ν +
          jacobianMat (azimuthalShiftMap (-ε)) x α δ *
            (∑ γ : Fin 4, partialDeriv (fun z => g z α β) γ (azimuthalShiftMap (-ε) x) *
              jacobianMat (azimuthalShiftMap (-ε)) x γ μ) *
            jacobianMat (azimuthalShiftMap (-ε)) x β ν +
          jacobianMat (azimuthalShiftMap (-ε)) x α δ *
            g (azimuthalShiftMap (-ε) x) α β *
            partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y β ν) μ x) := by
  let J := jacobianMat (azimuthalShiftMap (-ε))
  have hJ_diff : ∀ α τ : Fin 4, DifferentiableAt ℝ (fun y => J y α τ) x :=
    fun α τ => differentiableAt_jacobianMat_entry (-ε) hx α τ
  have hΨ_coord : ∀ γ : Fin 4, DifferentiableAt ℝ (fun y => azimuthalShiftMap (-ε) y γ) x :=
    fun γ => (contDiffAt_azimuthalShiftMap_coord (-ε) 1 γ hx).differentiableAt one_ne_zero
  have hG_comp_diff : ∀ α β : Fin 4,
      DifferentiableAt ℝ (fun y => g (azimuthalShiftMap (-ε) y) α β) x :=
    fun α β => (hg_diff α β).comp x (differentiableAt_pi.mpr hΨ_coord)
  have hrew : (fun y => pullbackMetric (azimuthalShiftMap (-ε)) g y δ ν) =
      fun y => ∑ α : Fin 4, ∑ β : Fin 4,
        (J y α δ * g (azimuthalShiftMap (-ε) y) α β) * J y β ν := by
    funext y
    simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrew]
  rw [partialDeriv_finset_sum Finset.univ
    (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hJ_diff α δ).fun_mul (hG_comp_diff α β)).fun_mul (hJ_diff β ν)) μ]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partialDeriv_finset_sum Finset.univ
    (fun β _ => ((hJ_diff α δ).fun_mul (hG_comp_diff α β)).fun_mul (hJ_diff β ν)) μ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [partialDeriv_mul ((hJ_diff α δ).fun_mul (hG_comp_diff α β)) (hJ_diff β ν) μ,
    partialDeriv_mul (hJ_diff α δ) (hG_comp_diff α β) μ,
    partialDeriv_comp (hg_diff α β) hΨ_coord μ]
  dsimp [J]
  ring

theorem christoffel_azimuthalPullback (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g z α β) (azimuthalShiftMap (-ε) x))
    (hSymm : (g (azimuthalShiftMap (-ε) x)).IsSymm)
    (hdet : IsUnit (g (azimuthalShiftMap (-ε) x)).det)
    (ρ μ ν : Fin 4) :
    christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x ρ μ ν =
      ∑ γ : Fin 4,
        jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) ρ γ *
          ((∑ α : Fin 4, ∑ β : Fin 4,
            christoffel g (azimuthalShiftMap (-ε) x) γ α β *
              jacobianMat (azimuthalShiftMap (-ε)) x α μ *
              jacobianMat (azimuthalShiftMap (-ε)) x β ν) +
            partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ ν) μ x) := by
  let J := jacobianMat (azimuthalShiftMap (-ε)) x
  let K := jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)
  let G := g (azimuthalShiftMap (-ε) x)
  let dJ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α τ σ =>
    partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α τ) σ x
  let dG : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ =>
    partialDeriv (fun z => g z α β) γ (azimuthalShiftMap (-ε) x)
  have hdJ_symm : ∀ α τ σ : Fin 4, dJ α τ σ = dJ α σ τ :=
    fun α τ σ => partialDeriv_jacobianMat_symm (-ε) hx α σ τ
  have hG_symm : ∀ α β : Fin 4, G α β = G β α :=
    fun α β => congrArg (fun M => M β α) hSymm.eq
  have hkoszul : ∀ δ : Fin 4,
      partialDeriv (fun y => pullbackMetric (azimuthalShiftMap (-ε)) g y δ ν) μ x +
        partialDeriv (fun y => pullbackMetric (azimuthalShiftMap (-ε)) g y δ μ) ν x -
        partialDeriv (fun y => pullbackMetric (azimuthalShiftMap (-ε)) g y μ ν) δ x =
      (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        J ε' δ * J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε')) +
        2 * ∑ ε' : Fin 4, ∑ β : Fin 4, J ε' δ * G ε' β * dJ β ν μ := by
    intro δ
    rw [partialDeriv_pullbackMetric_entry ε g hx hg_diff δ ν μ,
      partialDeriv_pullbackMetric_entry ε g hx hg_diff δ μ ν,
      partialDeriv_pullbackMetric_entry ε g hx hg_diff μ ν δ]
    change (∑ α : Fin 4, ∑ β : Fin 4,
        (dJ α δ μ * G α β * J β ν + J α δ * (∑ γ : Fin 4, dG α β γ * J γ μ) * J β ν +
          J α δ * G α β * dJ β ν μ)) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (dJ α δ ν * G α β * J β μ + J α δ * (∑ γ : Fin 4, dG α β γ * J γ ν) * J β μ +
          J α δ * G α β * dJ β μ ν)) -
      (∑ α : Fin 4, ∑ β : Fin 4,
        (dJ α μ δ * G α β * J β ν + J α μ * (∑ γ : Fin 4, dG α β γ * J γ δ) * J β ν +
          J α μ * G α β * dJ β ν δ)) = _
    have hA_cancel :
        (∑ α : Fin 4, ∑ β : Fin 4, dJ α δ μ * G α β * J β ν) =
          ∑ α : Fin 4, ∑ β : Fin 4, dJ α μ δ * G α β * J β ν := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hdJ_symm α δ μ]
    have hAC_cancel :
        (∑ α : Fin 4, ∑ β : Fin 4, dJ α δ ν * G α β * J β μ) =
          ∑ α : Fin 4, ∑ β : Fin 4, J α μ * G α β * dJ β ν δ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hdJ_symm β δ ν, hG_symm β α]
      ring
    have hC_eq :
        (∑ α : Fin 4, ∑ β : Fin 4, J α δ * G α β * dJ β μ ν) =
          ∑ α : Fin 4, ∑ β : Fin 4, J α δ * G α β * dJ β ν μ := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hdJ_symm β μ ν]
    have hB1 :
        (∑ α : Fin 4, ∑ β : Fin 4, J α δ * (∑ γ : Fin 4, dG α β γ * J γ μ) * J β ν) =
          ∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG ε' β α := by
      refine Finset.sum_congr rfl fun ε' _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hB2 :
        (∑ α : Fin 4, ∑ β : Fin 4, J α δ * (∑ γ : Fin 4, dG α β γ * J γ ν) * J β μ) =
          ∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG ε' α β := by
      refine Finset.sum_congr rfl fun ε' _ => Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hB3 :
        (∑ α : Fin 4, ∑ β : Fin 4, J α μ * (∑ γ : Fin 4, dG α β γ * J γ δ) * J β ν) =
          ∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG α β ε' := by
      simp only [Fin.sum_univ_four]
      ring
    simp only [Finset.sum_add_distrib]
    rw [hA_cancel, hAC_cancel, hC_eq, hB1, hB2, hB3]
    have hBcomb :
        (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG ε' β α) +
          (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG ε' α β) -
          (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, J ε' δ * J α μ * J β ν * dG α β ε') =
        ∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          J ε' δ * J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε') := by
      simp only [ ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ε' _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => by ring
    linarith
  unfold christoffel
  rw [pullbackMetric_azimuthalShiftMap_inv ε g hx hdet]
  have hJK : J * K = 1 := by
    have h := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx
    simpa [J, K, neg_neg] using h
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have hinv_entry : ∀ δ : Fin 4,
      (jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) *
        (g (azimuthalShiftMap (-ε) x))⁻¹ *
        (jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)).transpose) ρ δ =
      ∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ := by
    intro δ
    change (K * G⁻¹ * K.transpose) ρ δ = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hkoszul, hinv_entry]
  have hJK_entry : ∀ ε' σ : Fin 4, ∑ δ : Fin 4, J ε' δ * K δ σ = if ε' = σ then 1 else 0 := by
    intro ε' σ
    have h := congrArg (fun M => M ε' σ) hJK
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hGinvG_entry : ∀ γ β : Fin 4, ∑ σ : Fin 4, G⁻¹ γ σ * G σ β = if γ = β then 1 else 0 := by
    intro γ β
    have h := congrArg (fun M => M γ β) hGinvG
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  -- Collapse sum over δ first using ∑_δ J_{ε',δ} K_{δ,σ} = δ_{ε',σ}:
  have hpart1 :
      (1 / 2 : ℝ) * ∑ δ : Fin 4,
        (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) *
          (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            J ε' δ * J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε')) =
      ∑ γ : Fin 4, K ρ γ *
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((1 / 2 : ℝ) * ∑ σ : Fin 4, G⁻¹ γ σ * (dG σ β α + dG σ α β - dG α β σ)) *
            J α μ * J β ν) := by
    let B : Fin 4 → ℝ := fun σ => ∑ γ : Fin 4, K ρ γ * G⁻¹ γ σ
    have hB_fac : ∀ δ : Fin 4,
        (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) =
        ∑ σ : Fin 4, B σ * K δ σ := by
      intro δ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp [B]
      rw [Finset.sum_mul]
    have hA_fac : ∀ δ : Fin 4,
        (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          J ε' δ * J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε')) =
        ∑ ε' : Fin 4, J ε' δ *
          (∑ α : Fin 4, ∑ β : Fin 4, J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε')) := by
      intro δ
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    let A' : Fin 4 → ℝ := fun ε' =>
      ∑ α : Fin 4, ∑ β : Fin 4, J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε')
    calc (1 / 2 : ℝ) * ∑ δ : Fin 4,
          (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) *
            (∑ ε' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              J ε' δ * J α μ * J β ν * (dG ε' β α + dG ε' α β - dG α β ε'))
        = (1 / 2 : ℝ) * ∑ δ : Fin 4,
            (∑ σ : Fin 4, B σ * K δ σ) * (∑ ε' : Fin 4, J ε' δ * A' ε') := by
          congr 1
          refine Finset.sum_congr rfl fun δ _ => by rw [hB_fac δ, hA_fac δ]
      _ = (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ε' : Fin 4,
            (B σ * A' ε') * (∑ δ : Fin 4, J ε' δ * K δ σ) := by
          congr 1
          simp only [Fin.sum_univ_four]
          ring
      _ = (1 / 2 : ℝ) * ∑ σ : Fin 4, B σ * A' σ := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [hJK_entry]
          simp
      _ = ∑ γ : Fin 4, K ρ γ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              ((1 / 2 : ℝ) * ∑ σ : Fin 4, G⁻¹ γ σ * (dG σ β α + dG σ α β - dG α β σ)) *
                J α μ * J β ν) := by
          dsimp [B, A']
          rw [Finset.mul_sum]
          have h1 : (∑ σ : Fin 4, (1 / 2 : ℝ) *
              ((∑ γ : Fin 4, K ρ γ * G⁻¹ γ σ) *
                (∑ α : Fin 4, ∑ β : Fin 4, J α μ * J β ν * (dG σ β α + dG σ α β - dG α β σ)))) =
              ∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ *
                ((1 / 2 : ℝ) * G⁻¹ γ σ *
                  (∑ α : Fin 4, ∑ β : Fin 4, J α μ * J β ν * (dG σ β α + dG σ α β - dG α β σ))) := by
            trans (∑ σ : Fin 4, ∑ γ : Fin 4, K ρ γ *
                ((1 / 2 : ℝ) * G⁻¹ γ σ *
                  (∑ α : Fin 4, ∑ β : Fin 4, J α μ * J β ν * (dG σ β α + dG σ α β - dG α β σ))))
            · refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => by ring
            · exact Finset.sum_comm
          rw [h1]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Fin.sum_univ_four]
          ring
  have hpart2 :
      (1 / 2 : ℝ) * ∑ δ : Fin 4,
        (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) *
          (2 * ∑ ε' : Fin 4, ∑ β : Fin 4, J ε' δ * G ε' β * dJ β ν μ) =
      ∑ γ : Fin 4, K ρ γ * dJ γ ν μ := by
    let B : Fin 4 → ℝ := fun σ => ∑ γ : Fin 4, K ρ γ * G⁻¹ γ σ
    let C : Fin 4 → ℝ := fun ε' => ∑ β : Fin 4, G ε' β * dJ β ν μ
    have hB_fac : ∀ δ : Fin 4,
        (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) =
        ∑ σ : Fin 4, B σ * K δ σ := by
      intro δ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => by dsimp [B]; rw [Finset.sum_mul]
    have hC_fac : ∀ δ : Fin 4,
        (∑ ε' : Fin 4, ∑ β : Fin 4, J ε' δ * G ε' β * dJ β ν μ) =
        ∑ ε' : Fin 4, J ε' δ * C ε' := by
      intro δ
      refine Finset.sum_congr rfl fun ε' _ => ?_
      dsimp [C]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    calc (1 / 2 : ℝ) * ∑ δ : Fin 4,
          (∑ γ : Fin 4, ∑ σ : Fin 4, K ρ γ * G⁻¹ γ σ * K δ σ) *
            (2 * ∑ ε' : Fin 4, ∑ β : Fin 4, J ε' δ * G ε' β * dJ β ν μ)
        = (1 / 2 : ℝ) * ∑ δ : Fin 4,
            (∑ σ : Fin 4, B σ * K δ σ) * (2 * ∑ ε' : Fin 4, J ε' δ * C ε') := by
          congr 1
          refine Finset.sum_congr rfl fun δ _ => by rw [hB_fac δ, hC_fac δ]
      _ = ∑ σ : Fin 4, ∑ ε' : Fin 4,
            (B σ * C ε') * (∑ δ : Fin 4, J ε' δ * K δ σ) := by
          simp only [Fin.sum_univ_four]
          ring
      _ = ∑ σ : Fin 4, B σ * C σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [hJK_entry]
          simp
      _ = ∑ γ : Fin 4, ∑ β : Fin 4,
            (K ρ γ * dJ β ν μ) * (∑ σ : Fin 4, G⁻¹ γ σ * G σ β) := by
          dsimp [B, C]
          simp only [Fin.sum_univ_four]
          ring
      _ = ∑ γ : Fin 4, K ρ γ * dJ γ ν μ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          simp_rw [hGinvG_entry]
          simp
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, mul_add, hpart1, hpart2, ← Finset.sum_add_distrib]

theorem differentiableAt_det4 {M : Spacetime4 → MetricTensor4} {z : Spacetime4}
    (hM : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => M y μ ν) z) :
    DifferentiableAt ℝ (fun y => (M y).det) z := by
  have hrew : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine differentiableAt_const _ |>.fun_mul ?_
  have hprod : (fun y => ∏ i : Fin 4, M y (σ i) i) =
      fun y => ((M y (σ 0) 0 * M y (σ 1) 1) * M y (σ 2) 2) * M y (σ 3) 3 := by
    funext y; simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod]
  exact (((hM _ _).fun_mul (hM _ _)).fun_mul (hM _ _)).fun_mul (hM _ _)

theorem differentiableAt_inv_entry4 {M : Spacetime4 → MetricTensor4} {z : Spacetime4}
    (hM : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => M y μ ν) z)
    (hdet : (M z).det ≠ 0) (γ δ : Fin 4) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ γ δ) z := by
  have hadj : DifferentiableAt ℝ (fun y => (M y).adjugate γ δ) z := by
    have hrew : (fun y => (M y).adjugate γ δ) =
        fun y => (Matrix.updateRow (M y) δ (Pi.single γ 1)).det := by
      funext y; rw [Matrix.adjugate_apply]
    rw [hrew]
    refine differentiableAt_det4 fun μ ν => ?_
    by_cases hμ : μ = δ
    · subst hμ
      simp [Matrix.updateRow_self, differentiableAt_const]
    · simp [Matrix.updateRow_ne hμ, hM μ ν]
  have hrew_inv : (fun y => (M y)⁻¹ γ δ) =
      fun y => ((M y).det)⁻¹ * (M y).adjugate γ δ := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hrew_inv]
  exact ((differentiableAt_det4 hM).inv hdet).fun_mul hadj

theorem differentiableAt_christoffel {g : Spacetime4 → MetricTensor4} {z : Spacetime4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (fun y => g y μ ν) z)
    (hdet : (g z).det ≠ 0) (γ α β : Fin 4) :
    DifferentiableAt ℝ (fun y => christoffel g y γ α β) z := by
  have hg1 : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => g y μ ν) z :=
    fun μ ν => (hC2 μ ν).differentiableAt (by norm_num)
  have hpd1 : ∀ μ ν ρ : Fin 4,
      DifferentiableAt ℝ (fun y => partialDeriv (fun w => g w μ ν) ρ y) z := by
    intro μ ν ρ
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single ρ (1 : ℝ))
    exact L.differentiableAt.comp z
      (((hC2 μ ν).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  unfold christoffel
  refine (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun δ _ => ?_)
  exact (differentiableAt_inv_entry4 hg1 hdet γ δ).fun_mul
    (((hpd1 δ β α).fun_add (hpd1 δ α β)).fun_sub (hpd1 α β δ))

theorem riemannTensor_azimuthalPullback (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone)
    (hSymm : ∀ z ∈ SelfSimilarDoubleCone, (g z).IsSymm)
    (hdet : ∀ z ∈ SelfSimilarDoubleCone, (g z).det ≠ 0)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior)
    (ρ μ δ β' : Fin 4) :
    riemannTensor (pullbackMetric (azimuthalShiftMap (-ε)) g) x ρ μ δ β' =
      ∑ γ : Fin 4, ∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
        jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x) ρ γ *
          riemannTensor g (azimuthalShiftMap (-ε) x) γ α η θ *
          jacobianMat (azimuthalShiftMap (-ε)) x α μ *
          jacobianMat (azimuthalShiftMap (-ε)) x η δ *
          jacobianMat (azimuthalShiftMap (-ε)) x θ β' := by
  have hx_sp : x ∈ SpatialNonzero :=
    selfSimilarDoubleCone_subset_spatialNonzero (selfSimilarDoubleConeInterior_subset hx)
  let z₀ := azimuthalShiftMap (-ε) x
  have hz₀_int : z₀ ∈ SelfSimilarDoubleConeInterior :=
    azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (-ε) hx
  have hz₀_cone : z₀ ∈ SelfSimilarDoubleCone := selfSimilarDoubleConeInterior_subset hz₀_int
  have hgC2_at : ∀ α β : Fin 4, ContDiffAt ℝ 2 (fun z => g z α β) z₀ :=
    fun α β => (hgC2 α β).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hz₀_int)
  -- Eventual equality of christoffel (pullbackMetric ...) with transformed formula near x:
  have hchr_ev : ∀ r m n : Fin 4,
      (fun y => christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) y r m n) =ᶠ[𝓝 x]
      fun y => ∑ γ : Fin 4,
        jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) y) r γ *
          ((∑ α : Fin 4, ∑ β : Fin 4,
            christoffel g (azimuthalShiftMap (-ε) y) γ α β *
              jacobianMat (azimuthalShiftMap (-ε)) y α m *
              jacobianMat (azimuthalShiftMap (-ε)) y β n) +
            partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w γ n) m y) := by
    intro r m n
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    have hy_sp : y ∈ SpatialNonzero :=
      selfSimilarDoubleCone_subset_spatialNonzero (selfSimilarDoubleConeInterior_subset hy)
    have hzy_int : azimuthalShiftMap (-ε) y ∈ SelfSimilarDoubleConeInterior :=
      azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (-ε) hy
    have hzy_cone : azimuthalShiftMap (-ε) y ∈ SelfSimilarDoubleCone :=
      selfSimilarDoubleConeInterior_subset hzy_int
    have hdiff_y : ∀ α β : Fin 4,
        DifferentiableAt ℝ (fun z => g z α β) (azimuthalShiftMap (-ε) y) :=
      fun α β => ((hgC2 α β).contDiffAt
        (selfSimilarDoubleCone_mem_nhds_of_interior hzy_int)).differentiableAt (by norm_num)
    exact christoffel_azimuthalPullback ε g hy_sp hdiff_y (hSymm _ hzy_cone)
      (isUnit_iff_ne_zero.mpr (hdet _ hzy_cone)) r m n
  let J := jacobianMat (azimuthalShiftMap (-ε)) x
  let K := jacobianMat (azimuthalShiftMap ε) z₀
  let dJ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α τ σ =>
    partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α τ) σ x
  let ddJ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α τ σ κ =>
    partialDeriv (fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α τ) σ w) κ x
  let Γg : Fin 4 → Fin 4 → Fin 4 → ℝ := fun γ α β => christoffel g z₀ γ α β
  let dΓg : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun γ α β η =>
    partialDeriv (fun z => christoffel g z γ α β) η z₀
  -- Differentiate transformed christoffel along any κ:
  have hpd_chr : ∀ n κ : Fin 4,
      partialDeriv (fun y => christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) y ρ μ n) κ x =
        (∑ γ : Fin 4,
          (-∑ σ : Fin 4, ∑ τ : Fin 4, K ρ σ * dJ σ τ κ * K τ γ) *
            ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * J β n) + dJ γ n μ)) +
        ∑ γ : Fin 4, K ρ γ *
          ((∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n +
              Γg γ α β * dJ α μ κ * J β n +
              Γg γ α β * J α μ * dJ β n κ)) +
            ddJ γ n μ κ) := by
    intro n κ
    rw [partialDeriv, (hchr_ev ρ μ n).fderiv_eq]
    change partialDeriv _ κ x = _
    have hJ_d : ∀ α τ : Fin 4,
        DifferentiableAt ℝ (fun y => jacobianMat (azimuthalShiftMap (-ε)) y α τ) x :=
      fun α τ => differentiableAt_jacobianMat_entry (-ε) hx_sp α τ
    have hdJ_d : ∀ α τ σ : Fin 4,
        DifferentiableAt ℝ
          (fun y => partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w α τ) σ y) x :=
      fun α τ σ => differentiableAt_partialDeriv_jacobianMat_entry (-ε) hx_sp α τ σ
    have hΨ_coord : ∀ η : Fin 4, DifferentiableAt ℝ (fun y => azimuthalShiftMap (-ε) y η) x :=
      fun η => (contDiffAt_azimuthalShiftMap_coord (-ε) 1 η hx_sp).differentiableAt one_ne_zero
    have hK_d : ∀ γ : Fin 4,
        DifferentiableAt ℝ (fun y => jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) y) ρ γ) x := by
      intro γ
      exact (differentiableAt_jacobianMat_entry ε
        (azimuthalShiftMap_mem_spatialNonzero (-ε) hx_sp) ρ γ).comp x (differentiableAt_pi.mpr hΨ_coord)
    have hΓ_at : ∀ γ α β : Fin 4, DifferentiableAt ℝ (fun z => christoffel g z γ α β) z₀ :=
      fun γ α β => differentiableAt_christoffel hgC2_at (hdet z₀ hz₀_cone) γ α β
    have hΓ_comp : ∀ γ α β : Fin 4,
        DifferentiableAt ℝ (fun y => christoffel g (azimuthalShiftMap (-ε) y) γ α β) x :=
      fun γ α β => DifferentiableAt.comp (g := fun z => christoffel g z γ α β) x
        (hΓ_at γ α β) (differentiableAt_pi.mpr hΨ_coord)
    have hinner_d : ∀ γ : Fin 4, DifferentiableAt ℝ (fun y =>
        (∑ α : Fin 4, ∑ β : Fin 4,
          christoffel g (azimuthalShiftMap (-ε) y) γ α β *
            jacobianMat (azimuthalShiftMap (-ε)) y α μ *
            jacobianMat (azimuthalShiftMap (-ε)) y β n) +
          partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w γ n) μ y) x := by
      intro γ
      refine (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hΓ_comp γ α β).fun_mul (hJ_d α μ)).fun_mul (hJ_d β n)).fun_add (hdJ_d γ n μ)
    rw [partialDeriv_finset_sum Finset.univ
      (fun γ _ => (hK_d γ).fun_mul (hinner_d γ)) κ]
    have hsplit :
        (∑ γ : Fin 4,
          partialDeriv (fun y =>
            jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) y) ρ γ *
              ((∑ α : Fin 4, ∑ β : Fin 4,
                christoffel g (azimuthalShiftMap (-ε) y) γ α β *
                  jacobianMat (azimuthalShiftMap (-ε)) y α μ *
                  jacobianMat (azimuthalShiftMap (-ε)) y β n) +
                partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w γ n) μ y)) κ x) =
        (∑ γ : Fin 4,
          (-∑ σ : Fin 4, ∑ τ : Fin 4, K ρ σ * dJ σ τ κ * K τ γ) *
            ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * J β n) + dJ γ n μ)) +
        ∑ γ : Fin 4, K ρ γ *
          ((∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n +
              Γg γ α β * dJ α μ κ * J β n +
              Γg γ α β * J α μ * dJ β n κ)) +
            ddJ γ n μ κ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [partialDeriv_mul (hK_d γ) (hinner_d γ) κ,
        partialDeriv_jacobianMat_inv ε hx_sp κ ρ γ]
      congr 1
      congr 1
      rw [partialDeriv_add
        (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((hΓ_comp γ α β).fun_mul (hJ_d α μ)).fun_mul (hJ_d β n))
        (hdJ_d γ n μ) κ]
      dsimp only [ddJ]
      refine congrArg (fun a : ℝ => a + ddJ γ n μ κ) ?_
      rw [partialDeriv_finset_sum Finset.univ
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((hΓ_comp γ α β).fun_mul (hJ_d α μ)).fun_mul (hJ_d β n)) κ]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [partialDeriv_finset_sum Finset.univ
        (fun β _ => ((hΓ_comp γ α β).fun_mul (hJ_d α μ)).fun_mul (hJ_d β n)) κ]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [partialDeriv_mul ((hΓ_comp γ α β).fun_mul (hJ_d α μ)) (hJ_d β n) κ,
        partialDeriv_mul (hΓ_comp γ α β) (hJ_d α μ) κ,
        partialDeriv_comp (hΓ_at γ α β) hΨ_coord κ]
      dsimp [K, J, dJ, ddJ, Γg, dΓg, z₀]
      ring
    exact hsplit
  -- Now simplify riemannTensor (pullbackMetric ...) using hpd_chr and christoffel_azimuthalPullback:
  unfold riemannTensor
  rw [hpd_chr β' δ, hpd_chr δ β']
  have hchr_x : ∀ r m n : Fin 4,
      christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x r m n =
        ∑ γ : Fin 4, K r γ *
          ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α m * J β n) + dJ γ n m) := by
    intro r m n
    simpa [K, J, Γg, dJ, z₀] using (hchr_ev r m n).self_of_nhds
  -- Notice that in hpd_chr(n, κ), the first sum is:
  -- -∑ σ, ∑ τ, K ρ σ * dJ σ τ κ * christoffel(pullback) x τ μ n !
  have hfirst_cancel : ∀ n κ : Fin 4,
      (∑ γ : Fin 4,
        (-∑ σ : Fin 4, ∑ τ : Fin 4, K ρ σ * dJ σ τ κ * K τ γ) *
          ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * J β n) + dJ γ n μ)) =
      -∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) *
        christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n := by
    intro n κ
    let V : Fin 4 → ℝ := fun γ => (∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * J β n) + dJ γ n μ
    have hV : ∀ τ : Fin 4,
        christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n =
          ∑ γ : Fin 4, K τ γ * V γ := fun τ => hchr_x τ μ n
    simp_rw [hV]
    change (∑ γ : Fin 4, (-∑ σ : Fin 4, ∑ τ : Fin 4, K ρ σ * dJ σ τ κ * K τ γ) * V γ) =
      -∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) * (∑ γ : Fin 4, K τ γ * V γ)
    simp only [Fin.sum_univ_four]
    ring
  rw [hfirst_cancel β' δ, hfirst_cancel δ β']
  -- Expand only the first factor christoffel(pullback) x ρ κ τ in the quadratic term:
  have hquad_split : ∀ κ n : Fin 4,
      (∑ τ : Fin 4,
        christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x ρ κ τ *
          christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n) =
      (∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) *
        christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n) +
      ∑ γ : Fin 4, K ρ γ *
        (∑ η : Fin 4, ∑ τ : Fin 4,
          Γg γ η τ * J η κ *
            ((∑ α : Fin 4, ∑ β : Fin 4, Γg τ α β * J α μ * J β n) + dJ τ n μ)) := by
    intro κ n
    have hJK : J * K = 1 := by
      have h := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx_sp
      simpa [J, K, z₀, neg_neg] using h
    have hJK_entry : ∀ ζ τ' : Fin 4, ∑ τ : Fin 4, J ζ τ * K τ τ' = if ζ = τ' then 1 else 0 := by
      intro ζ τ'
      have h := congrArg (fun M => M ζ τ') hJK
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    let V : Fin 4 → ℝ := fun τ' => (∑ α : Fin 4, ∑ β : Fin 4, Γg τ' α β * J α μ * J β n) + dJ τ' n μ
    let P : Fin 4 → ℝ := fun ζ => ∑ γ : Fin 4, ∑ η : Fin 4, K ρ γ * Γg γ η ζ * J η κ
    have hP_fac : ∀ τ : Fin 4,
        (∑ γ : Fin 4, K ρ γ * (∑ η : Fin 4, ∑ ζ : Fin 4, Γg γ η ζ * J η κ * J ζ τ)) =
        ∑ ζ : Fin 4, P ζ * J ζ τ := by
      intro τ
      dsimp [P]
      simp only [Fin.sum_univ_four]
      ring
    calc (∑ τ : Fin 4,
          christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x ρ κ τ *
            christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n)
        = (∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) *
            christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n) +
          ∑ τ : Fin 4, (∑ ζ : Fin 4, P ζ * J ζ τ) * (∑ τ' : Fin 4, K τ τ' * V τ') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hchr_x ρ κ τ, hchr_x τ μ n]
          change ((∑ γ : Fin 4, K ρ γ *
              ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α κ * J β τ) + dJ γ τ κ)) *
            (∑ τ' : Fin 4, K τ τ' * V τ')) = _
          have h1 : (∑ γ : Fin 4, K ρ γ *
              ((∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α κ * J β τ) + dJ γ τ κ)) =
            (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) + (∑ ζ : Fin 4, P ζ * J ζ τ) := by
            rw [← hP_fac τ, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun σ _ => by ring
          rw [h1, add_mul]
      _ = (∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) *
            christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n) +
          ∑ τ' : Fin 4, ∑ ζ : Fin 4, (P ζ * V τ') * (∑ τ : Fin 4, J ζ τ * K τ τ') := by
          congr 1
          simp only [Fin.sum_univ_four]
          ring
      _ = (∑ τ : Fin 4, (∑ σ : Fin 4, K ρ σ * dJ σ τ κ) *
            christoffel (pullbackMetric (azimuthalShiftMap (-ε)) g) x τ μ n) +
          ∑ τ' : Fin 4, P τ' * V τ' := by
          congr 1
          refine Finset.sum_congr rfl fun τ' _ => ?_
          simp_rw [hJK_entry]
          simp
      _ = _ := by
          congr 1
          dsimp [P]
          change (∑ τ' : Fin 4, (∑ γ : Fin 4, ∑ η : Fin 4, K ρ γ * Γg γ η τ' * J η κ) * V τ') =
            ∑ γ : Fin 4, K ρ γ * (∑ η : Fin 4, ∑ τ' : Fin 4, Γg γ η τ' * J η κ * V τ')
          simp only [Fin.sum_univ_four]
          ring
  rw [Finset.sum_sub_distrib, hquad_split δ β', hquad_split β' δ]
  -- Symmetries needed for remaining cancellation:
  have hdJ_symm : ∀ α τ σ : Fin 4, dJ α τ σ = dJ α σ τ :=
    fun α τ σ => partialDeriv_jacobianMat_symm (-ε) hx_sp α σ τ
  have hddJ_cancel : ∀ γ : Fin 4, ddJ γ β' μ δ = ddJ γ δ μ β' := by
    intro γ
    have h1 : ddJ γ β' μ δ =
        partialDeriv (fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ μ) β' w) δ x := by
      dsimp [ddJ]
      have hev : (fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ β') μ w) =ᶠ[𝓝 x]
          fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ μ) β' w := by
        filter_upwards [spatialNonzero_mem_nhds hx_sp] with w hw
        exact partialDeriv_jacobianMat_symm (-ε) hw γ μ β'
      rw [partialDeriv, partialDeriv, hev.fderiv_eq]
    have h2 : ddJ γ δ μ β' =
        partialDeriv (fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ μ) δ w) β' x := by
      dsimp [ddJ]
      have hev : (fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ δ) μ w) =ᶠ[𝓝 x]
          fun w => partialDeriv (fun y => jacobianMat (azimuthalShiftMap (-ε)) y γ μ) δ w := by
        filter_upwards [spatialNonzero_mem_nhds hx_sp] with w hw
        exact partialDeriv_jacobianMat_symm (-ε) hw γ μ δ
      rw [partialDeriv, partialDeriv, hev.fderiv_eq]
    rw [h1, h2]
    exact partialDeriv_second_jacobianMat_symm (-ε) hx_sp γ β' μ δ
  have hΓ_symm : ∀ γ α β : Fin 4, Γg γ α β = Γg γ β α := by
    intro γ α β
    refine christoffel_symm ?_ γ α β
    filter_upwards [selfSimilarDoubleCone_mem_nhds_of_interior hz₀_int] with z hz
    exact hSymm z hz
  -- First cancel the F1 terms and group everything under ∑ γ : Fin 4, K ρ γ * (...):
  have hcancel_outer :
      ∀ (a1 a2 b1 b2 c2 d2 : ℝ),
        (-a1 + a2) - (-b1 + b2) + ((a1 + c2) - (b1 + d2)) = (a2 - b2) + (c2 - d2) := by
    intros; ring
  rw [hcancel_outer, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hrhs_group :
      (∑ γ : Fin 4, ∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
        K ρ γ * riemannTensor g z₀ γ α η θ * J α μ * J η δ * J θ β') =
      ∑ γ : Fin 4, K ρ γ *
        (∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
          riemannTensor g z₀ γ α η θ * J α μ * J η δ * J θ β') := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => by ring
  change _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
    K ρ γ * riemannTensor g z₀ γ α η θ * J α μ * J η δ * J θ β'
  rw [hrhs_group]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hfactorK : ∀ u v w t : ℝ,
      (K ρ γ * u - K ρ γ * v) + (K ρ γ * w - K ρ γ * t) =
        K ρ γ * ((u - v) + (w - t)) := by intros; ring
  rw [hfactorK]
  congr 1
  -- Separate the dJ/ddJ cancellation, dΓg terms, and Γg*Γg quadratic terms for fixed γ:
  have hdJ_cross1 :
      (∑ η : Fin 4, ∑ τ : Fin 4, Γg γ η τ * J η δ * dJ τ β' μ) =
      ∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * dJ α μ β' * J β δ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hΓ_symm γ β α, hdJ_symm α μ β']
    ring
  have hdJ_cross2 :
      (∑ η : Fin 4, ∑ τ : Fin 4, Γg γ η τ * J η β' * dJ τ δ μ) =
      ∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * dJ α μ δ * J β β' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hΓ_symm γ β α, hdJ_symm α μ δ]
    ring
  have hdJ_diag :
      (∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * dJ β β' δ) =
      ∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * dJ β δ β' := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hdJ_symm β δ β']
  have hQ_split : ∀ κ n : Fin 4,
      (∑ η : Fin 4, ∑ τ : Fin 4,
        Γg γ η τ * J η κ *
          ((∑ α : Fin 4, ∑ β : Fin 4, Γg τ α β * J α μ * J β n) + dJ τ n μ)) =
      (∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
        (∑ τ : Fin 4, Γg γ η τ * Γg τ α θ) * J α μ * J η κ * J θ n) +
      (∑ η : Fin 4, ∑ τ : Fin 4, Γg γ η τ * J η κ * dJ τ n μ) := by
    intro κ n
    have hsplit_inner :
        (∑ η : Fin 4, ∑ τ : Fin 4,
          Γg γ η τ * J η κ *
            ((∑ α : Fin 4, ∑ β : Fin 4, Γg τ α β * J α μ * J β n) + dJ τ n μ)) =
        (∑ η : Fin 4, ∑ τ : Fin 4,
          Γg γ η τ * J η κ * (∑ α : Fin 4, ∑ β : Fin 4, Γg τ α β * J α μ * J β n)) +
        (∑ η : Fin 4, ∑ τ : Fin 4, Γg γ η τ * J η κ * dJ τ n μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => mul_add _ _ _
    rw [hsplit_inner]
    congr 1
    trans (∑ η : Fin 4, ∑ α : Fin 4, ∑ θ : Fin 4,
        (∑ τ : Fin 4, Γg γ η τ * Γg τ α θ) * J α μ * J η κ * J θ n)
    · refine Finset.sum_congr rfl fun η _ => ?_
      simp only [Fin.sum_univ_four]
      ring
    · exact Finset.sum_comm
  have hF_split : ∀ n κ : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n +
          Γg γ α β * dJ α μ κ * J β n +
          Γg γ α β * J α μ * dJ β n κ)) =
      (∑ α : Fin 4, ∑ β : Fin 4, (∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n) +
      (∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * dJ α μ κ * J β n) +
      (∑ α : Fin 4, ∑ β : Fin 4, Γg γ α β * J α μ * dJ β n κ) := by
    intro n κ
    have h1 : ∀ α : Fin 4,
        (∑ β : Fin 4,
          ((∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n +
            Γg γ α β * dJ α μ κ * J β n +
            Γg γ α β * J α μ * dJ β n κ)) =
        (∑ β : Fin 4, (∑ η : Fin 4, dΓg γ α β η * J η κ) * J α μ * J β n) +
        (∑ β : Fin 4, Γg γ α β * dJ α μ κ * J β n) +
        (∑ β : Fin 4, Γg γ α β * J α μ * dJ β n κ) := by
      intro α
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [h1, Finset.sum_add_distrib]
  rw [hF_split β' δ, hF_split δ β', hQ_split δ β', hQ_split β' δ,
    hddJ_cancel γ, hdJ_diag, hdJ_cross1, hdJ_cross2]
  have halg : ∀ a1 a2 a3 d b1 b2 q1 q2 : ℝ,
      ((a1 + a2 + a3 + d) - (b1 + b2 + a3 + d)) + ((q1 + b2) - (q2 + a2)) =
        (a1 - b1) + (q1 - q2) := by intros; ring
  rw [halg]
  unfold riemannTensor
  dsimp only [dΓg, Γg]
  simp only [Fin.sum_univ_four]
  ring

theorem ricciTensor_azimuthalPullback (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone)
    (hSymm : ∀ z ∈ SelfSimilarDoubleCone, (g z).IsSymm)
    (hdet : ∀ z ∈ SelfSimilarDoubleCone, (g z).det ≠ 0)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    ricciTensor (pullbackMetric (azimuthalShiftMap (-ε)) g) x =
      pullbackMetric (azimuthalShiftMap (-ε)) (ricciTensor g) x := by
  have hx_sp : x ∈ SpatialNonzero :=
    selfSimilarDoubleCone_subset_spatialNonzero (selfSimilarDoubleConeInterior_subset hx)
  let J := jacobianMat (azimuthalShiftMap (-ε)) x
  let K := jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)
  have hJK : J * K = 1 := by
    have h := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx_sp
    simpa [J, K, neg_neg] using h
  have hJK_entry : ∀ η γ : Fin 4, ∑ δ : Fin 4, J η δ * K δ γ = if η = γ then 1 else 0 := by
    intro η γ
    have h := congrArg (fun M => M η γ) hJK
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  ext μ β'
  simp only [ricciTensor, pullbackMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [riemannTensor_azimuthalPullback ε g hgC2 hSymm hdet hx]
  let W : Fin 4 → Fin 4 → ℝ := fun γ η =>
    ∑ α : Fin 4, ∑ θ : Fin 4,
      J α μ * riemannTensor g (azimuthalShiftMap (-ε) x) γ α η θ * J θ β'
  have hW_fac : ∀ δ γ : Fin 4,
      (∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
        K δ γ * riemannTensor g (azimuthalShiftMap (-ε) x) γ α η θ * J α μ * J η δ * J θ β') =
      ∑ η : Fin 4, K δ γ * J η δ * W γ η := by
    intro δ γ
    dsimp [W]
    simp only [Fin.sum_univ_four]
    ring
  calc (∑ δ : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, ∑ η : Fin 4, ∑ θ : Fin 4,
        K δ γ * riemannTensor g (azimuthalShiftMap (-ε) x) γ α η θ * J α μ * J η δ * J θ β')
      = ∑ δ : Fin 4, ∑ γ : Fin 4, ∑ η : Fin 4, K δ γ * J η δ * W γ η := by
        refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => hW_fac δ γ
    _ = ∑ γ : Fin 4, ∑ η : Fin 4, W γ η * (∑ δ : Fin 4, J η δ * K δ γ) := by
        simp only [Fin.sum_univ_four]
        ring
    _ = ∑ γ : Fin 4, W γ γ := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        simp_rw [hJK_entry]
        simp
    _ = ∑ θ : Fin 4, (∑ α : Fin 4, J α μ * (∑ γ : Fin 4,
          riemannTensor g (azimuthalShiftMap (-ε) x) γ α γ θ)) * J θ β' := by
        dsimp [W]
        simp only [Fin.sum_univ_four]
        ring

/-! ## Part 4: Boundary Extension to `SelfSimilarDoubleCone` and Covariance of `IsSelfSimilarVacuumMetric` -/

theorem contDiffOn_two_jacobianMat_azimuthalShiftMap (ε : ℝ) (α μ : Fin 4) :
    ContDiffOn ℝ 2 (fun x => jacobianMat (azimuthalShiftMap ε) x α μ) SelfSimilarDoubleCone := by
  intro x hx
  have hx_sp : x ∈ SpatialNonzero := selfSimilarDoubleCone_subset_spatialNonzero hx
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
  have hc3 : ContDiffAt ℝ 3 (fun y => azimuthalShiftMap ε y α) x :=
    contDiffAt_azimuthalShiftMap_coord ε 3 α hx_sp
  exact (L.contDiff.contDiffAt.comp x (hc3.fderiv_right (m := 2) (by norm_num))).contDiffWithinAt

theorem contDiffOn_two_pullbackMetric_azimuthalShiftMap (ε : ℝ)
    {g : Spacetime4 → MetricTensor4}
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone) :
    ∀ μ ν : Fin 4,
      ContDiffOn ℝ 2 (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x μ ν)
        SelfSimilarDoubleCone := by
  intro μ ν
  have hΨ_c2 : ContDiffOn ℝ 2 (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone :=
    fun x hx => (contDiffAt_azimuthalShiftMap (-ε) 2
      (selfSimilarDoubleCone_subset_spatialNonzero hx)).contDiffWithinAt
  have hΨ_maps : Set.MapsTo (azimuthalShiftMap (-ε)) SelfSimilarDoubleCone SelfSimilarDoubleCone :=
    fun _ hx => azimuthalShiftMap_mem_selfSimilarDoubleCone (-ε) hx
  have hg_comp : ∀ α β : Fin 4,
      ContDiffOn ℝ 2 (fun x => g (azimuthalShiftMap (-ε) x) α β) SelfSimilarDoubleCone :=
    fun α β => (hgC2 α β).comp hΨ_c2 hΨ_maps
  have hrew : (fun x => pullbackMetric (azimuthalShiftMap (-ε)) g x μ ν) =
      fun x => ∑ β : Fin 4,
        (∑ α : Fin 4, jacobianMat (azimuthalShiftMap (-ε)) x α μ *
          g (azimuthalShiftMap (-ε) x) α β) *
        jacobianMat (azimuthalShiftMap (-ε)) x β ν := by
    funext x
    simp [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hrew]
  refine ContDiffOn.sum fun β _ => ?_
  refine (ContDiffOn.sum fun α _ => ?_).mul
    (contDiffOn_two_jacobianMat_azimuthalShiftMap (-ε) β ν)
  exact (contDiffOn_two_jacobianMat_azimuthalShiftMap (-ε) α μ).mul (hg_comp α β)

theorem pullbackMetric_azimuthalShiftMap_det (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) :
    (pullbackMetric (azimuthalShiftMap (-ε)) g x).det =
      (jacobianMat (azimuthalShiftMap (-ε)) x).det ^ 2 *
        (g (azimuthalShiftMap (-ε) x)).det := by
  unfold pullbackMetric
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem pullbackMetric_azimuthalShiftMap_det_lt_zero (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (hdet : (g (azimuthalShiftMap (-ε) x)).det < 0) :
    (pullbackMetric (azimuthalShiftMap (-ε)) g x).det < 0 := by
  rw [pullbackMetric_azimuthalShiftMap_det]
  have hJK := jacobianMat_azimuthalShiftMap_mul_right (-ε) hx
  have hdet_mul : (jacobianMat (azimuthalShiftMap (-ε)) x).det *
      (jacobianMat (azimuthalShiftMap (-(-ε))) (azimuthalShiftMap (-ε) x)).det = 1 := by
    rw [← Matrix.det_mul, hJK, Matrix.det_one]
  have hJ_ne : (jacobianMat (azimuthalShiftMap (-ε)) x).det ≠ 0 :=
    fun h0 => by rw [h0, zero_mul] at hdet_mul; exact zero_ne_one hdet_mul
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hJ_ne) hdet

theorem partialDerivWithin_eq_partialDeriv_of_interior {f : Spacetime4 → ℝ} {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleConeInterior) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone f α x = partialDeriv f α x := by
  rw [partialDerivWithin, partialDeriv,
    fderivWithin_of_mem_nhds (selfSimilarDoubleCone_mem_nhds_of_interior hx)]

theorem christoffelWithin_eq_christoffel_of_interior (h : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (γ α β : Fin 4) :
    christoffelWithin SelfSimilarDoubleCone h x γ α β = christoffel h x γ α β := by
  unfold christoffelWithin christoffel
  simp_rw [partialDerivWithin_eq_partialDeriv_of_interior hx]

theorem ricciTensorWithin_eq_ricciTensor_of_interior (h : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    ricciTensorWithin SelfSimilarDoubleCone h x = ricciTensor h x := by
  ext α β
  simp only [ricciTensorWithin, ricciTensor, Matrix.of_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold riemannTensorWithin riemannTensor
  have hev1 : (fun y => christoffelWithin SelfSimilarDoubleCone h y γ α β) =ᶠ[𝓝 x]
      fun y => christoffel h y γ α β := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    exact christoffelWithin_eq_christoffel_of_interior h hy γ α β
  have hev2 : (fun y => christoffelWithin SelfSimilarDoubleCone h y γ α γ) =ᶠ[𝓝 x]
      fun y => christoffel h y γ α γ := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    exact christoffelWithin_eq_christoffel_of_interior h hy γ α γ
  rw [partialDerivWithin_eq_partialDeriv_of_interior hx,
    partialDerivWithin_eq_partialDeriv_of_interior hx]
  have hd1 : partialDeriv (fun y => christoffelWithin SelfSimilarDoubleCone h y γ α β) γ x =
      partialDeriv (fun y => christoffel h y γ α β) γ x := by
    rw [partialDeriv, partialDeriv, hev1.fderiv_eq]
  have hd2 : partialDeriv (fun y => christoffelWithin SelfSimilarDoubleCone h y γ α γ) β x =
      partialDeriv (fun y => christoffel h y γ α γ) β x := by
    rw [partialDeriv, partialDeriv, hev2.fderiv_eq]
  rw [hd1, hd2]
  simp_rw [christoffelWithin_eq_christoffel_of_interior h hx]

theorem contDiffOn_one_det4 {M : Spacetime4 → MetricTensor4}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => M x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ 1 (fun x => (M x).det) SelfSimilarDoubleCone := by
  have hrew : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  have hprod : (fun x => ∏ i : Fin 4, M x (σ i) i) =
      fun x => ((M x (σ 0) 0 * M x (σ 1) 1) * M x (σ 2) 2) * M x (σ 3) 3 := by
    funext x; simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod]
  exact (((hM _ _).mul (hM _ _)).mul (hM _ _)).mul (hM _ _)

theorem contDiffOn_one_inv_entry4 {M : Spacetime4 → MetricTensor4}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => M x μ ν) SelfSimilarDoubleCone)
    (hdet : ∀ x ∈ SelfSimilarDoubleCone, (M x).det ≠ 0) (γ δ : Fin 4) :
    ContDiffOn ℝ 1 (fun x => (M x)⁻¹ γ δ) SelfSimilarDoubleCone := by
  have hadj : ContDiffOn ℝ 1 (fun x => (M x).adjugate γ δ) SelfSimilarDoubleCone := by
    have hrew : (fun x => (M x).adjugate γ δ) =
        fun x => (Matrix.updateRow (M x) δ (Pi.single γ 1)).det := by
      funext x; rw [Matrix.adjugate_apply]
    rw [hrew]
    refine contDiffOn_one_det4 fun μ ν => ?_
    by_cases hμ : μ = δ
    · subst hμ
      simpa [Matrix.updateRow_self] using contDiffOn_const
    · simpa [Matrix.updateRow_ne hμ] using hM μ ν
  have hrew_inv : (fun x => (M x)⁻¹ γ δ) =
      fun x => (M x).adjugate γ δ / (M x).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  rw [hrew_inv]
  exact hadj.div (contDiffOn_one_det4 hM) hdet

theorem continuousOn_ricciTensorWithin {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (hdet : ∀ x ∈ SelfSimilarDoubleCone, (h x).det ≠ 0) (α β : Fin 4) :
    ContinuousOn (fun x => ricciTensorWithin SelfSimilarDoubleCone h x α β)
      SelfSimilarDoubleCone := by
  have hC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => h x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hC2 μ ν).of_le (by norm_num)
  have hpd1 : ∀ μ ν ρ : Fin 4,
      ContDiffOn ℝ 1
        (fun x => partialDerivWithin SelfSimilarDoubleCone (fun y => h y μ ν) ρ x)
        SelfSimilarDoubleCone :=
    fun μ ν ρ => contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hC2 μ ν) ρ
  have hchr1 : ∀ γ σ τ : Fin 4,
      ContDiffOn ℝ 1 (fun x => christoffelWithin SelfSimilarDoubleCone h x γ σ τ)
        SelfSimilarDoubleCone := by
    intro γ σ τ
    unfold christoffelWithin
    refine contDiffOn_const.mul (ContDiffOn.sum fun δ _ => ?_)
    exact (contDiffOn_one_inv_entry4 hC1 hdet γ δ).mul
      (((hpd1 δ τ σ).add (hpd1 δ σ τ)).sub (hpd1 σ τ δ))
  simp only [ricciTensorWithin, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun γ _ => ?_
  unfold riemannTensorWithin
  refine ((continuousOn_partialDerivWithin_of_contDiffOn (hchr1 γ α β) le_rfl γ).sub
    (continuousOn_partialDerivWithin_of_contDiffOn (hchr1 γ α γ) le_rfl β)).add ?_
  refine continuousOn_finsetSum Finset.univ fun ε' _ => ?_
  exact (((hchr1 γ γ ε').continuousOn).mul ((hchr1 ε' α β).continuousOn)).sub
    (((hchr1 γ β ε').continuousOn).mul ((hchr1 ε' α γ).continuousOn))

theorem ricciTensorWithin_azimuthalPullback_eq_zero (ε : ℝ) (g : Spacetime4 → MetricTensor4)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone)
    (hSymm : ∀ z ∈ SelfSimilarDoubleCone, (g z).IsSymm)
    (hdet : ∀ z ∈ SelfSimilarDoubleCone, (g z).det < 0)
    (hvac : ∀ z ∈ SelfSimilarDoubleCone, ricciTensorWithin SelfSimilarDoubleCone g z = 0) :
    ∀ x ∈ SelfSimilarDoubleCone,
      ricciTensorWithin SelfSimilarDoubleCone
        (pullbackMetric (azimuthalShiftMap (-ε)) g) x = 0 := by
  intro x hx
  ext α β
  have hpC2 := contDiffOn_two_pullbackMetric_azimuthalShiftMap ε hgC2
  have hp_det_ne : ∀ y ∈ SelfSimilarDoubleCone,
      (pullbackMetric (azimuthalShiftMap (-ε)) g y).det ≠ 0 := by
    intro y hy
    exact ne_of_lt (pullbackMetric_azimuthalShiftMap_det_lt_zero ε g
      (selfSimilarDoubleCone_subset_spatialNonzero hy)
      (hdet _ (azimuthalShiftMap_mem_selfSimilarDoubleCone (-ε) hy)))
  have hg_det_ne : ∀ z ∈ SelfSimilarDoubleCone, (g z).det ≠ 0 :=
    fun z hz => ne_of_lt (hdet z hz)
  refine eqOn_selfSimilarDoubleCone_of_interior
    (continuousOn_ricciTensorWithin hpC2 hp_det_ne α β)
    continuousOn_const ?_ x hx
  intro y hy
  rw [ricciTensorWithin_eq_ricciTensor_of_interior _ hy,
    ricciTensor_azimuthalPullback ε g hgC2 hSymm hg_det_ne hy]
  have hzy_int : azimuthalShiftMap (-ε) y ∈ SelfSimilarDoubleConeInterior :=
    azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (-ε) hy
  have hric_z : ricciTensor g (azimuthalShiftMap (-ε) y) = 0 := by
    rw [← ricciTensorWithin_eq_ricciTensor_of_interior g hzy_int]
    exact hvac _ (selfSimilarDoubleConeInterior_subset hzy_int)
  simp [pullbackMetric, hric_z]

theorem hasDerivAt_ray {f : Spacetime4 → ℝ} {y : Spacetime4} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t • y)) :
    HasDerivAt (fun s : ℝ => f (s • y))
      (∑ α : Fin 4, y α * partialDeriv f α (t • y)) t := by
  have hray : HasDerivAt (fun s : ℝ => s • y) y t := by
    simpa [one_smul] using (hasDerivAt_id t).smul_const y
  let L : Spacetime4 →L[ℝ] ℝ := fderiv ℝ f (t • y)
  have hcomp : HasDerivAt (fun s : ℝ => f (s • y)) (L y) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hray
  have hval : L y = ∑ α : Fin 4, y α * partialDeriv f α (t • y) := by
    calc L y = L (∑ α : Fin 4, y α • Pi.single α (1 : ℝ)) :=
          congrArg L (spacetime4_eq_sum_single y)
      _ = ∑ α : Fin 4, y α * partialDeriv f α (t • y) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_smul, smul_eq_mul]
          rfl
  rwa [hval] at hcomp

theorem radialDeriv_azimuthalShiftMap (ε : ℝ) {y : Spacetime4}
    (hy : y ∈ SpatialNonzero) (α : Fin 4) :
    ∑ κ : Fin 4, y κ * jacobianMat (azimuthalShiftMap ε) y α κ =
      azimuthalShiftMap ε y α := by
  have hd1 : HasDerivAt (fun s : ℝ => azimuthalShiftMap ε (s • y) α)
      (∑ κ : Fin 4, y κ * jacobianMat (azimuthalShiftMap ε) y α κ) 1 := by
    have hdiff : DifferentiableAt ℝ (fun w => azimuthalShiftMap ε w α) ((1 : ℝ) • y) := by
      rw [one_smul]
      exact (contDiffAt_azimuthalShiftMap_coord ε 1 α hy).differentiableAt one_ne_zero
    simpa [jacobianMat, one_smul] using hasDerivAt_ray hdiff
  have hev : (fun s : ℝ => azimuthalShiftMap ε (s • y) α) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ => s * azimuthalShiftMap ε y α := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [azimuthalShiftMap_smul ε hs y, Pi.smul_apply, smul_eq_mul]
  have hd_lin : HasDerivAt (fun s : ℝ => s * azimuthalShiftMap ε y α)
      (azimuthalShiftMap ε y α) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (azimuthalShiftMap ε y α)
  have hd2 : HasDerivAt (fun s : ℝ => azimuthalShiftMap ε (s • y) α)
      (azimuthalShiftMap ε y α) 1 :=
    hd_lin.congr_of_eventuallyEq hev
  exact hd1.unique hd2

theorem jacobianMat_azimuthalShiftMap_smul (ε : ℝ) {c : ℝ} (hc : 0 < c)
    {y : Spacetime4} (hy : y ∈ SpatialNonzero) :
    jacobianMat (azimuthalShiftMap ε) (c • y) = jacobianMat (azimuthalShiftMap ε) y := by
  ext α μ
  let f1 : Spacetime4 → ℝ := fun w => azimuthalShiftMap ε (c • w) α
  let f2 : Spacetime4 → ℝ := fun w => c * azimuthalShiftMap ε w α
  have hfeq : f1 = f2 := by
    funext w
    dsimp [f1, f2]
    rw [azimuthalShiftMap_smul ε hc w, Pi.smul_apply, smul_eq_mul]
  have hcy_sp : c • y ∈ SpatialNonzero := by
    change 0 < spatialRadiusSq (c • y)
    rw [spatialRadiusSq_smul]
    have : 0 < spatialRadiusSq y := hy
    positivity
  have h1 : partialDeriv f1 μ y = c * jacobianMat (azimuthalShiftMap ε) (c • y) α μ := by
    dsimp [f1]
    have hf : DifferentiableAt ℝ (fun z => azimuthalShiftMap ε z α) (c • y) :=
      (contDiffAt_azimuthalShiftMap_coord ε 1 α hcy_sp).differentiableAt one_ne_zero
    have hΦ : ∀ β : Fin 4, DifferentiableAt ℝ (fun w : Spacetime4 => (c • w) β) y := by
      intro β
      change DifferentiableAt ℝ (fun w : Spacetime4 => c * w β) y
      exact (differentiableAt_const c).fun_mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β).differentiableAt)
    rw [partialDeriv_comp hf hΦ μ]
    have hJΦ : ∀ β : Fin 4,
        jacobianMat (fun w : Spacetime4 => c • w) y β μ = if μ = β then c else 0 := by
      intro β
      dsimp [jacobianMat]
      change partialDeriv (fun w : Spacetime4 => c * w β) μ y = _
      have hcoord : DifferentiableAt ℝ (fun w : Spacetime4 => w β) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β).differentiableAt
      rw [partialDeriv_mul (differentiableAt_const c) hcoord μ,
        partialDeriv_const, zero_mul, zero_add, partialDeriv_coord]
      split_ifs <;> ring
    simp_rw [hJΦ]
    simp [jacobianMat, mul_comm]
  have h2 : partialDeriv f2 μ y = c * jacobianMat (azimuthalShiftMap ε) y α μ := by
    dsimp [f2, jacobianMat]
    have hf : DifferentiableAt ℝ (fun w => azimuthalShiftMap ε w α) y :=
      (contDiffAt_azimuthalShiftMap_coord ε 1 α hy).differentiableAt one_ne_zero
    rw [partialDeriv_mul (differentiableAt_const c) hf μ,
      partialDeriv_const, zero_mul, zero_add]
  rw [hfeq] at h1
  exact mul_left_cancel₀ (ne_of_gt hc) (h1.symm.trans h2)

theorem radialDeriv_jacobianMat_azimuthalShiftMap (ε : ℝ) {y : Spacetime4}
    (hy : y ∈ SpatialNonzero) (α μ : Fin 4) :
    ∑ κ : Fin 4, y κ *
      partialDeriv (fun w => jacobianMat (azimuthalShiftMap ε) w α μ) κ y = 0 := by
  have hd1 : HasDerivAt
      (fun s : ℝ => jacobianMat (azimuthalShiftMap ε) (s • y) α μ)
      (∑ κ : Fin 4, y κ *
        partialDeriv (fun w => jacobianMat (azimuthalShiftMap ε) w α μ) κ y) 1 := by
    have hdiff : DifferentiableAt ℝ
        (fun w => jacobianMat (azimuthalShiftMap ε) w α μ) ((1 : ℝ) • y) := by
      rw [one_smul]
      exact differentiableAt_jacobianMat_entry ε hy α μ
    simpa [one_smul] using hasDerivAt_ray hdiff
  have hev : (fun s : ℝ => jacobianMat (azimuthalShiftMap ε) (s • y) α μ) =ᶠ[𝓝 (1 : ℝ)]
      fun _ : ℝ => jacobianMat (azimuthalShiftMap ε) y α μ := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [jacobianMat_azimuthalShiftMap_smul ε hs hy]
  have hd2 : HasDerivAt
      (fun s : ℝ => jacobianMat (azimuthalShiftMap ε) (s • y) α μ) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (jacobianMat (azimuthalShiftMap ε) y α μ)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

theorem lieDerivMetricWithin_eq_lieDerivMetric_of_interior
    (V : Spacetime4 → Spacetime4) (h : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    lieDerivMetricWithin SelfSimilarDoubleCone V h x = lieDerivMetric V h x := by
  ext μ ν
  simp only [lieDerivMetricWithin, lieDerivMetric, Matrix.of_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [partialDerivWithin_eq_partialDeriv_of_interior hx]

theorem continuousOn_lieDerivMetricWithin_homotheticVec {h : Spacetime4 → MetricTensor4}
    (hC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (μ ν : Fin 4) :
    ContinuousOn
      (fun x => lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x μ ν)
      SelfSimilarDoubleCone := by
  have hV_c1 : ∀ α : Fin 4,
      ContDiffOn ℝ 1 (fun x : Spacetime4 => homotheticVec x α) SelfSimilarDoubleCone :=
    fun α => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).contDiff.contDiffOn
  simp only [lieDerivMetricWithin, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun α _ => ?_
  refine (((hV_c1 α).continuousOn.mul
    (continuousOn_partialDerivWithin_of_contDiffOn (hC1 μ ν) le_rfl α)).add
    ((hC1 α ν).continuousOn.mul
      (continuousOn_partialDerivWithin_of_contDiffOn (hV_c1 α) le_rfl μ))).add
    ((hC1 μ α).continuousOn.mul
      (continuousOn_partialDerivWithin_of_contDiffOn (hV_c1 α) le_rfl ν))

theorem lieDerivMetricWithin_homotheticVec_azimuthalPullback (ε : ℝ)
    (g : Spacetime4 → MetricTensor4)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone)
    (hLie : ∀ z ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec g z = (2 : ℝ) • g z) :
    ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec
        (pullbackMetric (azimuthalShiftMap (-ε)) g) x =
      (2 : ℝ) • pullbackMetric (azimuthalShiftMap (-ε)) g x := by
  intro x hx
  ext μ ν
  have hpC2 := contDiffOn_two_pullbackMetric_azimuthalShiftMap ε hgC2
  have hpC1 : ∀ α β : Fin 4,
      ContDiffOn ℝ 1 (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w α β)
        SelfSimilarDoubleCone :=
    fun α β => (hpC2 α β).of_le (by norm_num)
  refine eqOn_selfSimilarDoubleCone_of_interior
    (continuousOn_lieDerivMetricWithin_homotheticVec hpC1 μ ν)
    (continuousOn_const.mul (hpC1 μ ν).continuousOn) ?_ x hx
  intro y hy
  have hy_sp : y ∈ SpatialNonzero :=
    selfSimilarDoubleCone_subset_spatialNonzero (selfSimilarDoubleConeInterior_subset hy)
  have hzy_int : azimuthalShiftMap (-ε) y ∈ SelfSimilarDoubleConeInterior :=
    azimuthalShiftMap_mem_selfSimilarDoubleConeInterior (-ε) hy
  have hzy_cone : azimuthalShiftMap (-ε) y ∈ SelfSimilarDoubleCone :=
    selfSimilarDoubleConeInterior_subset hzy_int
  rw [lieDerivMetricWithin_eq_lieDerivMetric_of_interior _ _ hy,
    lieDerivMetric_homotheticVec_apply]
  change (∑ κ : Fin 4, y κ *
      partialDeriv (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w μ ν) κ y) +
    2 * pullbackMetric (azimuthalShiftMap (-ε)) g y μ ν =
    2 * pullbackMetric (azimuthalShiftMap (-ε)) g y μ ν
  suffices hrad :
      ∑ κ : Fin 4, y κ *
        partialDeriv (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w μ ν) κ y = 0 by
    linarith
  have hJ_d : ∀ α τ : Fin 4,
      DifferentiableAt ℝ (fun w => jacobianMat (azimuthalShiftMap (-ε)) w α τ) y :=
    fun α τ => differentiableAt_jacobianMat_entry (-ε) hy_sp α τ
  have hΨ_coord : ∀ η : Fin 4, DifferentiableAt ℝ (fun w => azimuthalShiftMap (-ε) w η) y :=
    fun η => (contDiffAt_azimuthalShiftMap_coord (-ε) 1 η hy_sp).differentiableAt one_ne_zero
  have hg_at : ∀ α β : Fin 4,
      DifferentiableAt ℝ (fun z => g z α β) (azimuthalShiftMap (-ε) y) :=
    fun α β => ((hgC2 α β).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hzy_int)).differentiableAt (by norm_num)
  have hg_comp : ∀ α β : Fin 4,
      DifferentiableAt ℝ (fun w => g (azimuthalShiftMap (-ε) w) α β) y :=
    fun α β => (hg_at α β).comp y (differentiableAt_pi.mpr hΨ_coord)
  have hrew : (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w μ ν) =
      fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        jacobianMat (azimuthalShiftMap (-ε)) w α μ *
          g (azimuthalShiftMap (-ε) w) α β *
          jacobianMat (azimuthalShiftMap (-ε)) w β ν := by
    funext w
    simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
  have hterm_pd : ∀ κ : Fin 4,
      partialDeriv (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w μ ν) κ y =
        ∑ α : Fin 4, ∑ β : Fin 4,
          ((partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w α μ) κ y *
              g (azimuthalShiftMap (-ε) y) α β +
            jacobianMat (azimuthalShiftMap (-ε)) y α μ *
              (∑ σ : Fin 4, partialDeriv (fun z => g z α β) σ (azimuthalShiftMap (-ε) y) *
                jacobianMat (azimuthalShiftMap (-ε)) y σ κ)) *
            jacobianMat (azimuthalShiftMap (-ε)) y β ν +
          jacobianMat (azimuthalShiftMap (-ε)) y α μ *
            g (azimuthalShiftMap (-ε) y) α β *
            partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w β ν) κ y) := by
    intro κ
    rw [hrew, partialDeriv_finset_sum Finset.univ
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hJ_d α μ).fun_mul (hg_comp α β)).fun_mul (hJ_d β ν)) κ]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDeriv_finset_sum Finset.univ
      (fun β _ => ((hJ_d α μ).fun_mul (hg_comp α β)).fun_mul (hJ_d β ν)) κ]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_mul ((hJ_d α μ).fun_mul (hg_comp α β)) (hJ_d β ν) κ,
      partialDeriv_mul (hJ_d α μ) (hg_comp α β) κ,
      partialDeriv_comp (hg_at α β) hΨ_coord κ]
  have hg_rad : ∀ α β : Fin 4,
      ∑ σ : Fin 4, (azimuthalShiftMap (-ε) y) σ *
        partialDeriv (fun z => g z α β) σ (azimuthalShiftMap (-ε) y) = 0 := by
    intro α β
    have hL := congrArg (fun M => M α β) (hLie (azimuthalShiftMap (-ε) y) hzy_cone)
    rw [lieDerivMetricWithin_eq_lieDerivMetric_of_interior _ _ hzy_int,
      lieDerivMetric_homotheticVec_apply] at hL
    simp only [Matrix.smul_apply, smul_eq_mul] at hL
    linarith
  simp_rw [hterm_pd]
  trans (∑ α : Fin 4, ∑ β : Fin 4,
      ((∑ κ : Fin 4, y κ *
          partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w α μ) κ y) *
          g (azimuthalShiftMap (-ε) y) α β * jacobianMat (azimuthalShiftMap (-ε)) y β ν +
        jacobianMat (azimuthalShiftMap (-ε)) y α μ *
          (∑ σ : Fin 4,
            (∑ κ : Fin 4, y κ * jacobianMat (azimuthalShiftMap (-ε)) y σ κ) *
              partialDeriv (fun z => g z α β) σ (azimuthalShiftMap (-ε) y)) *
          jacobianMat (azimuthalShiftMap (-ε)) y β ν +
        jacobianMat (azimuthalShiftMap (-ε)) y α μ * g (azimuthalShiftMap (-ε) y) α β *
          (∑ κ : Fin 4, y κ *
            partialDeriv (fun w => jacobianMat (azimuthalShiftMap (-ε)) w β ν) κ y)))
  · simp only [Fin.sum_univ_four]
    ring
  · refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [radialDeriv_jacobianMat_azimuthalShiftMap (-ε) hy_sp α μ,
      radialDeriv_jacobianMat_azimuthalShiftMap (-ε) hy_sp β ν]
    simp_rw [radialDeriv_azimuthalShiftMap (-ε) hy_sp]
    rw [hg_rad α β]
    ring

theorem scale_invariant_of_lieDerivMetricWithin_homotheticVec
    {h : Spacetime4 → MetricTensor4}
    (hC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (hLie : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x = (2 : ℝ) • h x)
    {c : ℝ} (hc : 0 < c) {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    h (c • x) = h x := by
  ext μ ν
  have hsmul_maps : Set.MapsTo (fun y : Spacetime4 => c • y)
      SelfSimilarDoubleCone SelfSimilarDoubleCone := by
    intro y hy
    refine ⟨?_, ?_⟩
    · change 0 < spatialRadiusSq (c • y)
      rw [spatialRadiusSq_smul]
      have : 0 < spatialRadiusSq y := hy.1
      positivity
    · change ((c • y) 0) ^ 2 ≤ spatialRadiusSq (c • y)
      rw [spatialRadiusSq_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : y 0 ^ 2 ≤ spatialRadiusSq y := hy.2
      nlinarith [sq_nonneg c]
  have hsmul_cont : Continuous (fun y : Spacetime4 => c • y) := by fun_prop
  refine eqOn_selfSimilarDoubleCone_of_interior
    ((hC1 μ ν).continuousOn.comp hsmul_cont.continuousOn hsmul_maps)
    (hC1 μ ν).continuousOn ?_ x hx
  intro y hy
  let φ : ℝ → ℝ := fun t => h (t • y) μ ν
  have ht_int : ∀ {t : ℝ}, 0 < t → t • y ∈ SelfSimilarDoubleConeInterior := by
    intro t ht
    refine ⟨?_, ?_⟩
    · change 0 < spatialRadiusSq (t • y)
      rw [spatialRadiusSq_smul]
      have : 0 < spatialRadiusSq y := hy.1
      positivity
    · change ((t • y) 0) ^ 2 < spatialRadiusSq (t • y)
      rw [spatialRadiusSq_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : y 0 ^ 2 < spatialRadiusSq y := hy.2
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      nlinarith
  have hφ_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt φ 0 t := by
    intro t ht
    have hty := ht_int ht
    have hdiff : DifferentiableAt ℝ (fun w => h w μ ν) (t • y) :=
      ((hC1 μ ν).contDiffAt
        (selfSimilarDoubleCone_mem_nhds_of_interior hty)).differentiableAt one_ne_zero
    have hd := hasDerivAt_ray hdiff
    have hL := congrArg (fun M => M μ ν) (hLie (t • y) (selfSimilarDoubleConeInterior_subset hty))
    rw [lieDerivMetricWithin_eq_lieDerivMetric_of_interior _ _ hty,
      lieDerivMetric_homotheticVec_apply] at hL
    simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] at hL
    have hrad0 : ∑ α : Fin 4, (t * y α) * partialDeriv (fun w => h w μ ν) α (t • y) = 0 := by
      linarith
    have hfac : ∑ α : Fin 4, (t * y α) * partialDeriv (fun w => h w μ ν) α (t • y) =
        t * (∑ α : Fin 4, y α * partialDeriv (fun w => h w μ ν) α (t • y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hfac] at hrad0
    have hzero : ∑ α : Fin 4, y α * partialDeriv (fun w => h w μ ν) α (t • y) = 0 :=
      (mul_eq_zero.mp hrad0).resolve_left (ne_of_gt ht)
    rwa [hzero] at hd
  have hconst_seg : ∀ {a b : ℝ}, 0 < a → a < b → φ b = φ a := by
    intro a b ha hab
    have hcont : ContinuousOn φ (Set.Icc a b) := fun t ht =>
      (hφ_deriv (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo a b) := fun t ht =>
      (hφ_deriv (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hab hcont hdiff
    have hdξ : deriv φ ξ = 0 := (hφ_deriv (lt_trans ha hξ.1)).deriv
    have h0 : (φ b - φ a) / (b - a) = 0 := by rw [← hslope, hdξ]
    rw [div_eq_zero_iff] at h0
    rcases h0 with hsub | hba
    · linarith
    · exfalso; linarith
  rcases lt_trichotomy c 1 with hlt | rfl | hgt
  · simpa [φ, one_smul] using (hconst_seg hc hlt).symm
  · simp [one_smul]
  · simpa [φ, one_smul] using hconst_seg zero_lt_one hgt

theorem pullbackMetric_azimuthalShiftMap_spatial_posDef (ε : ℝ)
    (g : Spacetime4 → MetricTensor4) {x : Spacetime4} (hx : x ∈ SpatialNonzero)
    (hpos : ∀ w : Fin 3 → ℝ, w ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3,
        w i * g (azimuthalShiftMap (-ε) x) i.succ j.succ * w j) :
    ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3,
        v i * pullbackMetric (azimuthalShiftMap (-ε)) g x i.succ j.succ * v j := by
  intro v hv
  let J := jacobianMat (azimuthalShiftMap (-ε)) x
  let K := jacobianMat (azimuthalShiftMap ε) (azimuthalShiftMap (-ε) x)
  let V : Spacetime4 := ![0, v 0, v 1, v 2]
  have hJ0 : ∀ μ : Fin 4, J 0 μ = if μ = 0 then 1 else 0 := by
    intro μ
    dsimp [J, jacobianMat]
    exact partialDeriv_coord 0 μ x
  let w : Fin 3 → ℝ := fun i => ∑ k : Fin 3, J i.succ k.succ * v k
  have hJV_zero : (Matrix.mulVec J V) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [hJ0, V]
  have hJV_succ : ∀ i : Fin 3, (Matrix.mulVec J V) i.succ = w i := by
    intro i
    dsimp [w]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [V, Matrix.cons_val_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> rfl
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hJV_eq0 : Matrix.mulVec J V = 0 := by
      ext μ
      fin_cases μ
      · exact hJV_zero
      · simpa [hw0] using hJV_succ 0
      · simpa [hw0] using hJV_succ 1
      · simpa [hw0] using hJV_succ 2
    have hKJ : K * J = 1 := by
      have h := jacobianMat_azimuthalShiftMap_mul_left (-ε) hx
      simpa [J, K, neg_neg] using h
    have hV0 : V = 0 := by
      calc V = Matrix.mulVec (1 : MetricTensor4) V := (Matrix.one_mulVec V).symm
        _ = Matrix.mulVec (K * J) V := by rw [hKJ]
        _ = Matrix.mulVec K (Matrix.mulVec J V) := (Matrix.mulVec_mulVec V K J).symm
        _ = Matrix.mulVec K 0 := by rw [hJV_eq0]
        _ = 0 := Matrix.mulVec_zero K
    apply hv
    ext i
    fin_cases i
    · exact congrFun hV0 1
    · exact congrFun hV0 2
    · exact congrFun hV0 3
  have hentry_succ : ∀ i j : Fin 3,
      pullbackMetric (azimuthalShiftMap (-ε)) g x i.succ j.succ =
        ∑ k : Fin 3, ∑ l : Fin 3,
          J k.succ i.succ * g (azimuthalShiftMap (-ε) x) k.succ l.succ * J l.succ j.succ := by
    intro i j
    simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
    change ∑ β : Fin 4, (∑ α : Fin 4, J α i.succ * g (azimuthalShiftMap (-ε) x) α β) * J β j.succ = _
    rw [Fin.sum_univ_succ]
    have h0j : J 0 j.succ = 0 := by simp [hJ0, Fin.succ_ne_zero]
    rw [h0j, mul_zero, zero_add]
    trans (∑ l : Fin 3, ∑ k : Fin 3,
        J k.succ i.succ * g (azimuthalShiftMap (-ε) x) k.succ l.succ * J l.succ j.succ)
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.sum_univ_succ]
      have h0i : J 0 i.succ = 0 := by simp [hJ0, Fin.succ_ne_zero]
      rw [h0i, zero_mul, zero_add, Finset.sum_mul]
    · exact Finset.sum_comm
  have hquad_eq :
      (∑ i : Fin 3, ∑ j : Fin 3,
        v i * pullbackMetric (azimuthalShiftMap (-ε)) g x i.succ j.succ * v j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        w i * g (azimuthalShiftMap (-ε) x) i.succ j.succ * w j := by
    simp_rw [hentry_succ]
    dsimp [w]
    simp only [Fin.sum_univ_three]
    ring
  rw [hquad_eq]
  exact hpos w hw_ne

theorem isSelfSimilarVacuumMetric_azimuthalPullback (ε : ℝ)
    (g : Spacetime4 → MetricTensor4)
    (hgC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun z => g z μ ν) SelfSimilarDoubleCone)
    (hgVac : IsSelfSimilarVacuumMetric g SelfSimilarDoubleCone)
    (htime : ∀ y ∈ UnitRadiusDoubleConeSlice,
      pullbackMetric (azimuthalShiftMap (-ε)) g y 0 0 < 0) :
    IsSelfSimilarVacuumMetric
      (pullbackMetric (azimuthalShiftMap (-ε)) g) SelfSimilarDoubleCone := by
  have hSymm : ∀ z ∈ SelfSimilarDoubleCone, (g z).IsSymm := fun z hz => (hgVac z hz).1.1
  have hdet : ∀ z ∈ SelfSimilarDoubleCone, (g z).det < 0 := fun z hz => (hgVac z hz).1.2.1
  have hLie : ∀ z ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec g z = (2 : ℝ) • g z :=
    fun z hz => (hgVac z hz).2.1
  have hvac : ∀ z ∈ SelfSimilarDoubleCone,
      ricciTensorWithin SelfSimilarDoubleCone g z = 0 :=
    fun z hz => (hgVac z hz).2.2
  have hpC2 := contDiffOn_two_pullbackMetric_azimuthalShiftMap ε hgC2
  have hpC1 : ∀ μ ν : Fin 4,
      ContDiffOn ℝ 1 (fun w => pullbackMetric (azimuthalShiftMap (-ε)) g w μ ν)
        SelfSimilarDoubleCone :=
    fun μ ν => (hpC2 μ ν).of_le (by norm_num)
  have hpLie := lieDerivMetricWithin_homotheticVec_azimuthalPullback ε g hgC2 hLie
  have hpRic := ricciTensorWithin_azimuthalPullback_eq_zero ε g hgC2 hSymm hdet hvac
  intro x hx
  have hx_sp : x ∈ SpatialNonzero := selfSimilarDoubleCone_subset_spatialNonzero hx
  have hzx_cone : azimuthalShiftMap (-ε) x ∈ SelfSimilarDoubleCone :=
    azimuthalShiftMap_mem_selfSimilarDoubleCone (-ε) hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hpLie x hx, hpRic x hx⟩
  · exact pullbackMetric_isSymm (azimuthalShiftMap (-ε)) g x (hSymm _ hzx_cone)
  · exact pullbackMetric_azimuthalShiftMap_det_lt_zero ε g hx_sp (hdet _ hzx_cone)
  · let r := spatialRadius x
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hx.1
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    let y : Spacetime4 := r⁻¹ • x
    have hy_slice : y ∈ UnitRadiusDoubleConeSlice := by
      refine ⟨?_, ?_⟩
      · change spatialRadiusSq (r⁻¹ • x) = 1
        rw [spatialRadiusSq_smul]
        have hr2 : r ^ 2 = spatialRadiusSq x := by
          dsimp [r, spatialRadius]; exact Real.sq_sqrt (le_of_lt hx.1)
        have hne : spatialRadiusSq x ≠ 0 := ne_of_gt hx.1
        rw [inv_pow, hr2, inv_mul_cancel₀ hne]
      · change |(r⁻¹ • x) 0| ≤ 1
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_inv_pos]
        rw [inv_mul_le_iff₀ hr_pos, mul_one]
        have hx0_le : x 0 ^ 2 ≤ r ^ 2 := by
          dsimp [r, spatialRadius]; rw [Real.sq_sqrt (le_of_lt hx.1)]; exact hx.2
        exact abs_le_of_sq_le_sq hx0_le (le_of_lt hr_pos)
    have hy_cone : y ∈ SelfSimilarDoubleCone := by
      refine ⟨?_, ?_⟩
      · rw [hy_slice.1]; norm_num
      · rw [hy_slice.1]
        have h1 := abs_le.mp hy_slice.2
        nlinarith
    have hx_eq : r • y = x := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
    rw [← hx_eq, scale_invariant_of_lieDerivMetricWithin_homotheticVec hpC1 hpLie hr_pos hy_cone]
    exact htime y hy_slice
  · exact pullbackMetric_azimuthalShiftMap_spatial_posDef ε g hx_sp (hgVac _ hzx_cone).1.2.2.2

end

end TruthMines.SelfSimilarVacuumTwist
