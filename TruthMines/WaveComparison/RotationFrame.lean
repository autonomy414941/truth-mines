import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TruthMines.Core.MeasureTheory.OrthogonalHaar

/-!
# Rotated frames in three dimensions

For `g` in the orthogonal group `O(3)`, `frame g 0, frame g 1, frame g 2` is the standard frame
rotated by `g⁻¹`. Left translation of `g` acts on the frame by rotations in coordinate planes, so
averages over `O(3)` are invariant under such rotations. The file also contains differentiation
under the integral sign over a compact space.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar

namespace TruthMines.WaveComparison

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard frame rotated by `g⁻¹`. -/
noncomputable def frame (g : Orth 3) (j : Fin 3) : E3 :=
  orthApply g⁻¹ (EuclideanSpace.single j 1)

theorem norm_frame (g : Orth 3) (j : Fin 3) : ‖frame g j‖ = 1 := by
  rw [frame, norm_orthApply]; simp

theorem continuous_frame (j : Fin 3) : Continuous (fun g : Orth 3 => frame g j) :=
  (continuous_orthApply_const _).comp continuous_inv

/-- The rotated frame as an orthonormal basis. -/
noncomputable def frameBasis (g : Orth 3) : OrthonormalBasis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map (orthToLinearIsometryEquiv g⁻¹)

theorem frameBasis_apply (g : Orth 3) (j : Fin 3) : frameBasis g j = frame g j := by
  simp [frameBasis, frame, orthToLinearIsometryEquiv_apply]

/-- Rotation by `θ` in the plane of the first two coordinates. -/
noncomputable def planeRotOne (θ : ℝ) : Orth 3 :=
  ⟨!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith⟩

/-- Rotation by `θ` in the plane of the first and third coordinates. -/
noncomputable def planeRotTwo (θ : ℝ) : Orth 3 :=
  ⟨!![Real.cos θ, 0, -Real.sin θ; 0, 1, 0; Real.sin θ, 0, Real.cos θ], by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith⟩

/-- The vector `cos θ e + sin θ b`. -/
noncomputable def rotP (e b : E3) (θ : ℝ) : E3 := Real.cos θ • e + Real.sin θ • b

/-- The vector `-sin θ e + cos θ b`. -/
noncomputable def rotQ (e b : E3) (θ : ℝ) : E3 := -Real.sin θ • e + Real.cos θ • b

theorem rotP_zero (e b : E3) : rotP e b 0 = e := by simp [rotP]

theorem rotQ_zero (e b : E3) : rotQ e b 0 = b := by simp [rotQ]

theorem hasDerivAt_rotP (e b : E3) (θ : ℝ) : HasDerivAt (rotP e b) (rotQ e b θ) θ :=
  ((Real.hasDerivAt_cos θ).smul_const e).add ((Real.hasDerivAt_sin θ).smul_const b)

theorem hasDerivAt_rotQ (e b : E3) (θ : ℝ) : HasDerivAt (rotQ e b) (-rotP e b θ) θ := by
  have h := ((Real.hasDerivAt_sin θ).neg.smul_const e).add ((Real.hasDerivAt_cos θ).smul_const b)
  refine h.congr_deriv ?_
  simp only [rotP, neg_smul, neg_add]

theorem continuous_rotP (j : Fin 3) :
    Continuous (fun z : ℝ × Orth 3 => rotP (frame z.2 0) (frame z.2 j) z.1) :=
  ((Real.continuous_cos.comp continuous_fst).smul ((continuous_frame 0).comp continuous_snd)).add
    ((Real.continuous_sin.comp continuous_fst).smul ((continuous_frame j).comp continuous_snd))

theorem continuous_rotQ (j : Fin 3) :
    Continuous (fun z : ℝ × Orth 3 => rotQ (frame z.2 0) (frame z.2 j) z.1) :=
  ((Real.continuous_sin.comp continuous_fst).neg.smul
    ((continuous_frame 0).comp continuous_snd)).add
    ((Real.continuous_cos.comp continuous_fst).smul ((continuous_frame j).comp continuous_snd))

/-- Left translations act on the frame by rotations in a coordinate plane containing the first
axis. -/
theorem exists_rotation {j : Fin 3} (hj : j ≠ 0) :
    ∃ k : ℝ → Orth 3, ∀ (θ : ℝ) (g : Orth 3),
      frame (k θ * g) 0 = rotP (frame g 0) (frame g j) θ ∧
      frame (k θ * g) j = rotQ (frame g 0) (frame g j) θ := by
  have key : ∀ (G : Orth 3) (θ : ℝ),
      orthApply G (EuclideanSpace.single 0 1) =
        Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single j 1 →
      orthApply G (EuclideanSpace.single j 1) =
        -Real.sin θ • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single j 1 →
      ∀ g : Orth 3,
        frame (G⁻¹ * g) 0 = rotP (frame g 0) (frame g j) θ ∧
        frame (G⁻¹ * g) j = rotQ (frame g 0) (frame g j) θ := by
    intro G θ h0 hj' g
    simp only [frame, mul_inv_rev, inv_inv, orthApply_mul, rotP, rotQ]
    rw [h0, hj']
    simp only [orthApply_add, orthApply_smul, and_self]
  have hcases : j = 1 ∨ j = 2 := by
    fin_cases j
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with rfl | rfl
  · refine ⟨fun θ => (planeRotOne θ)⁻¹, fun θ g => key (planeRotOne θ) θ ?_ ?_ g⟩ <;>
      · ext i
        fin_cases i <;> simp [orthApply_coord, planeRotOne]
  · refine ⟨fun θ => (planeRotTwo θ)⁻¹, fun θ g => key (planeRotTwo θ) θ ?_ ?_ g⟩ <;>
      · ext i
        fin_cases i <;> simp [orthApply_coord, planeRotTwo]

/-- A continuous function on `O(3)` is integrable. -/
theorem integrable_of_continuous {f : Orth 3 → ℝ} (hf : Continuous f) :
    Integrable f (orthHaar 3) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiation under the integral sign over a compact space. -/
theorem hasDerivAt_integral_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F F' : ℝ → X → ℝ} {s : Set ℝ} (hs : IsOpen s) {r : ℝ} (hr : r ∈ s)
    (hF : ∀ a ∈ s, ∀ x, HasDerivAt (fun b => F b x) (F' a x) a)
    (hFc : ∀ a ∈ s, Continuous (F a))
    (hF'c : ContinuousOn (fun q : ℝ × X => F' q.1 q.2) (s ×ˢ univ)) :
    HasDerivAt (fun a => ∫ x, F a x ∂μ) (∫ x, F' r x ∂μ) r := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs r hr
  have hsub : Metric.closedBall r (ε / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (Metric.closedBall r (ε / 2) ×ˢ (univ : Set X)) :=
    (isCompact_closedBall r (ε / 2)).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'c.mono (prod_mono hsub subset_rfl))
  have hF'r : Continuous (F' r) := by
    rw [← continuousOn_univ]
    exact hF'c.comp (f := fun x : X => (r, x)) (by fun_prop) (fun x _ => ⟨hr, mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall r (ε / 2))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds r (half_pos hε)) ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · filter_upwards [hs.mem_nhds hr] with a ha
    exact (hFc a ha).aestronglyMeasurable
  · exact (hFc r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hF'r.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x a ha => hC (a, x) ⟨ha, mem_univ _⟩
  · exact Filter.Eventually.of_forall fun x a ha => hF a (hsub ha) x

end TruthMines.WaveComparison
