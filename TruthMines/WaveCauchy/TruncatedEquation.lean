import Mathlib.Topology.MetricSpace.Contracting
import TruthMines.WaveCauchy.ConeUniqueness
import TruthMines.WaveCauchy.RetardedOperator

/-!
# Global solutions for a nonlinearity with compact support

For `G : ℝ → ℝ` smooth with compact support and smooth compactly supported data the equation
`u_tt - Δu + G(u) = 0` in three space dimensions has a `C²` solution on `[0, S]` for every `S`. The
solution is found as a fixed point in a weighted space of bounded continuous functions. Its spatial
regularity comes from the smooth dependence of the fixed point on translations of the data.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped BoundedContinuousFunction ContDiff Laplacian NNReal

namespace TruthMines.WaveCauchy

section Laplacian

variable {f : E3 → ℝ}

theorem laplacian_eq_comp (f : E3 → ℝ) : Δ f = (fun B : E3 →L[ℝ] E3 →L[ℝ] ℝ =>
    B (frame 1 0) (frame 1 0) + B (frame 1 1) (frame 1 1) + B (frame 1 2) (frame 1 2)) ∘
      fderiv ℝ (fderiv ℝ f) :=
  funext fun y => laplacian_eq_frame f y 1

theorem contDiff_laplacian (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have h3 : ∀ v : E3, ContDiff ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ f) y v v) := fun v =>
    (h2.clm_apply contDiff_const).clm_apply contDiff_const
  rw [laplacian_eq_comp]
  exact ((h3 _).add (h3 _)).add (h3 _)

theorem hasCompactSupport_laplacian (hf : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [laplacian_eq_comp]
  exact ((hf.fderiv ℝ).fderiv ℝ).comp_left (by simp)

end Laplacian

section Weights

/-- The function `a(t) f(x)` as a bounded linear function of `f`. -/
noncomputable def tensorL (a : ℝ →ᵇ ℝ) : (E3 →ᵇ ℝ) →L[ℝ] BX :=
  (mulB (a.compContinuous ⟨Prod.fst, continuous_fst⟩)).comp
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Prod.snd, continuous_snd⟩)

theorem tensorL_apply (a : ℝ →ᵇ ℝ) (f : E3 →ᵇ ℝ) (z : ℝ × E3) :
    tensorL a f z = a z.1 * f z.2 := rfl

/-- Clamped time as a bounded continuous function. -/
noncomputable def clampB {S : ℝ} (hS : 0 ≤ S) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (clamp S) (continuous_clamp S) S fun t => by
    rw [Real.norm_of_nonneg (clamp_nonneg S t)]
    exact clamp_le hS t

/-- The weight `exp (μ t)` with clamped time. -/
noncomputable def expB {S : ℝ} (hS : 0 ≤ S) (μ : ℝ) : BX :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : ℝ × E3 => Real.exp (μ * clamp S z.1))
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_clamp S).comp continuous_fst))) (Real.exp (|μ| * S))
    fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      calc μ * clamp S z.1 ≤ |μ| * clamp S z.1 :=
            mul_le_mul_of_nonneg_right (le_abs_self μ) (clamp_nonneg S z.1)
        _ ≤ |μ| * S := mul_le_mul_of_nonneg_left (clamp_le hS _) (abs_nonneg μ)

theorem expB_apply {S : ℝ} (hS : 0 ≤ S) (μ : ℝ) (z : ℝ × E3) :
    expB hS μ z = Real.exp (μ * clamp S z.1) := rfl

/-- The function `f(x + h) + t g(x + h)` with clamped time, as a function of `h`. -/
noncomputable def freePart {S : ℝ} (hS : 0 ≤ S) (f g : E3 →ᵇ ℝ) (h : E3) : BX :=
  tensorL 1 (translate f h) + tensorL (clampB hS) (translate g h)

theorem freePart_apply {S : ℝ} (hS : 0 ≤ S) (f g : E3 →ᵇ ℝ) (h : E3) (z : ℝ × E3) :
    freePart hS f g h z = f (z.2 + h) + clamp S z.1 * g (z.2 + h) := by
  simp [freePart, tensorL_apply, clampB]

theorem contDiff_freePart {S : ℝ} (hS : 0 ≤ S) {f g : E3 →ᵇ ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (translate f)) (hg : ContDiff ℝ n (translate g)) :
    ContDiff ℝ n (freePart hS f g) :=
  ((tensorL 1).contDiff.comp hf).add ((tensorL (clampB hS)).contDiff.comp hg)

end Weights

section FixedPoint

variable {S lam : ℝ} (hS : 0 ≤ S) (hlam : 0 < lam) (G : ℝ →ᵇ ℝ) (φ ψ : E3 → BX)

/-- The right-hand side `ψ - G(φ + exp (λ t) v)` for translated data. -/
noncomputable def source (h : E3) (v : BX) : BX :=
  ψ h - superpose G (φ h + mulB (expB hS lam) v)

theorem source_apply (h : E3) (v : BX) (z : ℝ × E3) :
    source hS (lam := lam) G φ ψ h v z
      = ψ h z - G (φ h z + Real.exp (lam * clamp S z.1) * v z) := rfl

/-- The fixed-point map for the weighted unknown. -/
noncomputable def fixMap (z : E3 × BX) : BX :=
  retOp hlam S (mulB (expB hS (-lam)) (source hS (lam := lam) G φ ψ z.1 z.2))

variable {G φ ψ}

theorem contDiff_source {n : ℕ∞ω} (hG : ContDiff ℝ n (superpose G : BX → BX))
    (hφ : ContDiff ℝ n φ) (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (fun z : E3 × BX => source hS (lam := lam) G φ ψ z.1 z.2) :=
  (hψ.comp contDiff_fst).sub (hG.comp ((hφ.comp contDiff_fst).add
    ((mulB (expB hS lam)).contDiff.comp contDiff_snd)))

theorem contDiff_fixMap {n : ℕ∞ω} (hG : ContDiff ℝ n (superpose G : BX → BX))
    (hφ : ContDiff ℝ n φ) (hψ : ContDiff ℝ n ψ) : ContDiff ℝ n (fixMap hS hlam G φ ψ) :=
  (retOp hlam S).contDiff.comp ((mulB (expB hS (-lam))).contDiff.comp
    (contDiff_source hS hG hφ hψ))

theorem lipschitz_fixMap {C : ℝ≥0} (hC : LipschitzWith C G) (hl : 2 * (C : ℝ) ≤ lam ^ 2) (h : E3) :
    LipschitzWith (1 / 2) (fun v => fixMap hS hlam G φ ψ (h, v)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have hdiff : fixMap hS hlam G φ ψ (h, v) - fixMap hS hlam G φ ψ (h, w)
      = retOp hlam S (mulB (expB hS (-lam))
        (source hS (lam := lam) G φ ψ h v - source hS (lam := lam) G φ ψ h w)) := by
    simp only [fixMap, map_sub]
  have hb : ‖mulB (expB hS (-lam))
      (source hS (lam := lam) G φ ψ h v - source hS (lam := lam) G φ ψ h w)‖ ≤ C * dist v w := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have h1 := hC.dist_le_mul (φ h z + Real.exp (lam * clamp S z.1) * w z)
      (φ h z + Real.exp (lam * clamp S z.1) * v z)
    have h2 : dist (φ h z + Real.exp (lam * clamp S z.1) * w z)
        (φ h z + Real.exp (lam * clamp S z.1) * v z)
        = Real.exp (lam * clamp S z.1) * dist (w z) (v z) := by
      rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.dist_eq]
    have h3 : dist (w z) (v z) ≤ dist v w := by
      rw [dist_comm v w]
      exact BoundedContinuousFunction.dist_coe_le_dist z
    have h4 : Real.exp (-lam * clamp S z.1) * Real.exp (lam * clamp S z.1) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [h2] at h1
    have h5 : mulB (expB hS (-lam))
        (source hS (lam := lam) G φ ψ h v - source hS (lam := lam) G φ ψ h w) z
        = Real.exp (-lam * clamp S z.1) * (G (φ h z + Real.exp (lam * clamp S z.1) * w z)
          - G (φ h z + Real.exp (lam * clamp S z.1) * v z)) := by
      rw [mulB_apply, expB_apply, BoundedContinuousFunction.sub_apply, source_apply, source_apply]
      ring
    rw [h5, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
    calc Real.exp (-lam * clamp S z.1) * dist (G (φ h z + Real.exp (lam * clamp S z.1) * w z))
          (G (φ h z + Real.exp (lam * clamp S z.1) * v z))
        ≤ Real.exp (-lam * clamp S z.1)
          * (C * (Real.exp (lam * clamp S z.1) * dist (w z) (v z))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * (Real.exp (-lam * clamp S z.1) * Real.exp (lam * clamp S z.1))
          * dist (w z) (v z) := by ring
      _ = C * dist (w z) (v z) := by rw [h4, mul_one]
      _ ≤ C * dist v w := mul_le_mul_of_nonneg_left h3 C.2
  rw [dist_eq_norm, hdiff]
  refine (norm_retOp_le hlam S _).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hd : 0 ≤ dist v w := dist_nonneg
  calc _ ≤ (C : ℝ) * dist v w := hb
    _ ≤ lam ^ 2 / 2 * dist v w := mul_le_mul_of_nonneg_right (by linarith) hd
    _ = ((1 / 2 : ℝ≥0) : ℝ) * dist v w * lam ^ 2 := by push_cast; ring

/-- Translating the data translates the source. -/
theorem source_shift (hφ : ∀ h, φ h = shift h (φ 0)) (hψ : ∀ h, ψ h = shift h (ψ 0)) (h : E3)
    (v : BX) : source hS (lam := lam) G φ ψ h (shift h v)
      = shift h (source hS (lam := lam) G φ ψ 0 v) := by
  refine BoundedContinuousFunction.ext fun z => ?_
  rw [shift_apply, source_apply, source_apply, hφ h, hψ h]
  rfl

theorem fixMap_shift (hφ : ∀ h, φ h = shift h (φ 0)) (hψ : ∀ h, ψ h = shift h (ψ 0)) (h : E3)
    (v : BX) : fixMap hS hlam G φ ψ (h, shift h v) = shift h (fixMap hS hlam G φ ψ (0, v)) := by
  rw [fixMap, fixMap, ← retOp_shift]
  congr 1
  simp only [source_shift hS hφ hψ]
  rfl

end FixedPoint

/-- **Global solutions of the truncated equation.** -/
theorem exists_truncated_solution {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {u₀ u₁ : E3 → ℝ} (h₀ : ContDiff ℝ ∞ u₀) (h₁ : ContDiff ℝ ∞ u₁) (hc₀ : HasCompactSupport u₀)
    (hc₁ : HasCompactSupport u₁) {S : ℝ} (hS : 0 ≤ S) :
    ∃ U : ℝ → E3 → ℝ, ContDiff ℝ 2 (fun z : ℝ × E3 => U z.1 z.2) ∧ (∀ x, U 0 x = u₀ x) ∧
      (∀ x, HasDerivAt (fun t => U t x) (u₁ x) 0) ∧
      ∀ t ∈ Icc 0 S, ∀ x, waveOp U t x + G (U t x) = 0 := by
  obtain ⟨C, hC⟩ := hG.lipschitzWith_of_hasCompactSupport hGc (by simp)
  have hlam : (0 : ℝ) < C + 1 := by positivity
  have hl : 2 * (C : ℝ) ≤ (C + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (C : ℝ)]
  have hL₀ := contDiff_laplacian h₀
  have hL₁ := contDiff_laplacian h₁
  have hLc₀ := hasCompactSupport_laplacian hc₀
  have hLc₁ := hasCompactSupport_laplacian hc₁
  set Gb : ℝ →ᵇ ℝ := bcf G hG.continuous hGc with hGb
  set φ : E3 → BX := freePart hS (bcf u₀ h₀.continuous hc₀) (bcf u₁ h₁.continuous hc₁) with hφdef
  set ψ : E3 → BX := freePart hS (bcf _ hL₀.continuous hLc₀) (bcf _ hL₁.continuous hLc₁)
    with hψdef
  have hφ : ContDiff ℝ (2 : ℕ) φ :=
    contDiff_freePart hS (contDiff_translate 2 _ h₀ hc₀) (contDiff_translate 2 _ h₁ hc₁)
  have hψ : ContDiff ℝ (2 : ℕ) ψ :=
    contDiff_freePart hS (contDiff_translate 2 _ hL₀ hLc₀) (contDiff_translate 2 _ hL₁ hLc₁)
  have hGs : ContDiff ℝ (2 : ℕ) (superpose Gb : BX → BX) := contDiff_superpose 2 G hG hGc
  have hφs : ∀ h, φ h = shift h (φ 0) := fun h => BoundedContinuousFunction.ext fun z => by
    simp [hφdef, freePart_apply]
  have hψs : ∀ h, ψ h = shift h (ψ 0) := fun h => BoundedContinuousFunction.ext fun z => by
    simp [hψdef, freePart_apply]
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hLip := lipschitz_fixMap hS hlam (G := Gb) (φ := φ) (ψ := ψ) hC hl
  have hcon : ∀ h, ContractingWith (1 / 2) (fun v => fixMap hS hlam Gb φ ψ (h, v)) := fun h =>
    ⟨hhalf, hLip h⟩
  -- the fixed points for all translated data
  let V : E3 → BX := fun h => ContractingWith.fixedPoint _ (hcon h)
  have hV : ∀ h, fixMap hS hlam Gb φ ψ (h, V h) = V h := fun h => (hcon h).fixedPoint_isFixedPt
  have hVd : ContDiff ℝ (2 : ℕ) V :=
    contDiff_fixedPoint (by simp) (contDiff_fixMap hS hlam hGs hφ hψ) hhalf hLip hV
  have hVs : ∀ h, shift h (V 0) = V h := fun h =>
    eq_of_fixed hhalf (hLip h) (by rw [fixMap_shift hS hlam hφs hψs, hV 0]) (hV h)
  let g₀ : BX := source hS (lam := (C + 1 : ℝ)) Gb φ ψ 0 (V 0)
  have hg₀ : ContDiff ℝ 2 (fun h => shift h g₀) := by
    have h1 : (fun h => shift h g₀) = fun h => source hS (lam := (C + 1 : ℝ)) Gb φ ψ h (V h) := by
      funext h
      rw [← hVs h, source_shift hS hφs hψs]
    rw [h1]
    exact_mod_cast (contDiff_source hS hGs hφ hψ).comp (contDiff_id.prodMk hVd)
  obtain ⟨g', g'', hg⟩ := spatialC2_of_shift hg₀
  -- the unweighted unknown is the retarded potential of `g₀`
  have hVret : ∀ t ∈ Icc 0 S, ∀ x,
      Real.exp ((C + 1 : ℝ) * clamp S t) * V 0 (t, x) = ret g₀ (t, x) := by
    intro t ht x
    have h1 : V 0 (t, x) = Real.exp (-(C + 1 : ℝ) * t) * ret g₀ (t, x) := by
      rw [← hV 0]
      exact retOp_weight hlam ht x fun σ hσ y => by
        rw [mulB_apply, expB_apply, clamp_of_mem hσ]
    rw [h1, clamp_of_mem ht, ← mul_assoc, ← Real.exp_add,
      show (C + 1 : ℝ) * t + -(C + 1 : ℝ) * t = 0 by ring, Real.exp_zero, one_mul]
  have hfree : ContDiff ℝ 2 (fun z : ℝ × E3 => u₀ z.2 + z.1 * u₁ z.2) :=
    ((h₀.of_le (by simp)).comp contDiff_snd).add
      (contDiff_fst.mul ((h₁.of_le (by simp)).comp contDiff_snd))
  have hret : ContDiff ℝ 2 (fun z : ℝ × E3 => ret g₀ (z.1, z.2)) := contDiff_ret hg
  refine ⟨fun t x => (u₀ x + t * u₁ x) + ret g₀ (t, x), hfree.add hret, fun x => ?_, fun x => ?_,
    fun t ht x => ?_⟩
  · simp [ret_zero]
  · refine ((((hasDerivAt_id (0 : ℝ)).mul_const (u₁ x)).const_add (u₀ x)).add
      (hasDerivAt_ret_zero hg x)).congr_deriv ?_
    simp
  · have hw : waveOp (fun s y => u₀ y + s * u₁ y) t x = -(Δ u₀ x + t * Δ u₁ x) := by
      have h1 : iteratedDeriv 2 (fun s : ℝ => u₀ x + s * u₁ x) t = 0 := by
        have h2 : deriv (fun s : ℝ => u₀ x + s * u₁ x) = fun _ => u₁ x := by
          funext s
          exact ((((hasDerivAt_id s).mul_const (u₁ x)).const_add (u₀ x)).congr_deriv
            (one_mul _)).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
        simp
      have h3 : Δ (fun y => u₀ y + t * u₁ y) x = Δ u₀ x + t * Δ u₁ x := by
        have c0 : ContDiffAt ℝ 2 u₀ x := (h₀.of_le (by simp)).contDiffAt
        have c1 : ContDiffAt ℝ 2 u₁ x := (h₁.of_le (by simp)).contDiffAt
        have h4 : Δ (u₀ + t • u₁) x = Δ u₀ x + Δ (t • u₁) x :=
          c0.laplacian_add (c1.const_smul t)
        rw [InnerProductSpace.laplacian_smul t c1] at h4
        exact h4
      rw [waveOp, h1, h3, zero_sub]
    have hval : g₀ (t, x) = (Δ u₀ x + t * Δ u₁ x) - G ((u₀ x + t * u₁ x) + ret g₀ (t, x)) := by
      have h1 : g₀ (t, x) = ψ 0 (t, x)
          - Gb (φ 0 (t, x) + Real.exp ((C + 1 : ℝ) * clamp S t) * V 0 (t, x)) := rfl
      rw [h1, hVret t ht x, hψdef, hφdef, freePart_apply, freePart_apply]
      simp only [clamp_of_mem ht, add_zero, bcf_apply, hGb]
    rw [waveOp_add hfree hret, hw, waveOp_ret hg, hval]
    ring

end TruthMines.WaveCauchy
