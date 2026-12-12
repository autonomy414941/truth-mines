import TruthMines.YauMinimalHypersurfaceEigenvalue.FocalTubeRiccatiAndSecondOrderBounds

/-!
# Two-Domain Third-Order Bochner-Reilly-Kato Bounds and Constant-Curvature Chern/Steklov Constants

Combines the unconditional algebraic curvature-variance and harmonic three-jet Kato machinery from
`HarmonicKatoAndCurvatureAlgebra.lean` with the unconditional degree-four telescoping focal-tube
trace theorem from `FocalTubeRiccatiAndSecondOrderBounds.lean` to derive sharpened closed-form
eigenvalue and Dirichlet-to-Neumann / Steklov estimates for closed embedded minimal hypersurfaces
`Σ^m ⊂ S^{m+1}` (studying **Yau's First Eigenvalue Conjecture**, 1982):

1. **Unconditional pointwise Lemma 4.4 & upgraded Lemma 4.5 + zero-calculus endpoint concavity**:
   - Derives both the mixed normal-tangential Hessian jump estimate and the trace-free tangential
     Hessian jump estimate (`q_{var}(m) = (m - 2)² / (m (m - 1))`, strictly improving Y. Zhao
     `arXiv:2603.20890v1`, Lemma 4.5 by `1 / m`) directly from `traceFree_principalCurv_max_sq_bound`
     and `refined_traceFree_hessian_jump_bound`, together with zero-calculus concave/convex
     endpoint optimization on closed intervals.
2. **Conditional slice-integrated focal-tube + three-jet trace bridge & general third-order bound**:
   - Restricts `SurfaceIntegralFunctional` strictly to continuous functions on a compact space
     `Sigma` (`{f : Sigma → ℝ // Continuous f}`), derives the combined focal-tube + three-jet
     boundary Hessian trace inequality (`focalTube_threeJet_combined_trace_bound`) conditionally on
     `FocalTubeTwoDomainThreeJetSliceProfile` by integrating `sphereHarmonicThreeJet_weighted_kato_young`
     pointwise over each parallel slice `Sigma` via `sliceSurfPlus r` and `sliceSurfMinus r` and
     composing with `sharpened_focal_tube_trace_theorem`, and proves conditionally on the elliptic
     harmonic-extension / Reilly / third-order Bochner model `TwoDomainThirdOrderMinimalModel` that
     `sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`,
     where `sharpenedGeneralMinimalEigenvalueBound` **unconditionally and strictly exceeds** both
     Y. Zhao (`arXiv:2603.20890v2`, Theorem 1.1 & Eq. 68) and J. Yu (`arXiv:2606.10962v2`,
     Theorem 1.2) for every `m ≥ 2`, `0 ≤ |A|_{min} ≤ Λ`, and `Λ ≥ √m`.
3. **Constant-`|A|` Bochner-Reilly method constant vs. Ruihan Chen (`arXiv:2611.26893v2`)**:
   - For minimal hypersurfaces of constant `|A| ≥ √m` (equivalently constant scalar curvature
     `R = m (m - 1) - |A|²`, where Ruihan Chen `arXiv:2611.26893v2` reports the full
     potential-theoretic resolution `λ₁ = m` via spherical single-layer potentials and heat-kernel
     comparison), proves that within the local third-order Bochner-Reilly framework
     `TwoDomainThirdOrderMinimalModel` the uniform constant-`|A|` coefficient sharpens from Zhao's
     `c_{Zhao}(m) < 211 / 5000 = 0.0422` to `sharpenedChernConstantCurvCoeff m > 71 / 1000`
     (`> 3 / 40 = 0.075` at `m = 4`).
4. **Sharpened constant-`|A|` Dirichlet-to-Neumann / Steklov energy & volume constant**:
   - Proves conditionally on `TwoDomainThirdOrderMinimalModel` that
     `E_{dir} / ∫_Σ f² ≤ sharpenedConstantCurvEnergyConst m / |A|`, paired with the unconditional
     universal inequality `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m`
     for every `m ≥ 2` (sharpening Y. Zhao `arXiv:2603.20890v1`, Lemma 5.1 & Theorem 1.4).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section: Continuous-Function Positive Surface Functional & Zero-Calculus Concavity Helpers -/

/-- Positive linear surface-integral functional restricted strictly to the space
`{f : Sigma → ℝ // Continuous f}` of continuous real-valued functions on a compact topological
space `Sigma` (modeling Riemannian surface integration `f ↦ ∫_Σ f dS` on a closed embedded minimal
hypersurface `Σ^m ⊂ S^{m+1}`, where every continuous function on compact `Σ^m` is bounded and
integrable, ruling out unbounded pointwise bump sums). -/
structure SurfaceIntegralFunctional (Sigma : Type*)
    [TopologicalSpace Sigma] [CompactSpace Sigma] where
  int : {f : Sigma → ℝ // Continuous f} → ℝ
  map_add_sub : ∀ f g : {f : Sigma → ℝ // Continuous f},
    int ⟨fun p => f.1 p + g.1 p, f.2.add g.2⟩ = int f + int g
  map_const_mul_sub : ∀ (c : ℝ) (f : {f : Sigma → ℝ // Continuous f}),
    int ⟨fun p => c * f.1 p, continuous_const.mul f.2⟩ = c * int f
  nonneg_of_pointwise_sub : ∀ f : {f : Sigma → ℝ // Continuous f},
    (∀ p : Sigma, 0 ≤ f.1 p) → 0 ≤ int f

namespace SurfaceIntegralFunctional

/-- Evaluate `I` on a function `f : Sigma → ℝ` paired with its continuity proof `hf`. -/
def eval {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f) : ℝ :=
  I.int ⟨f, hf⟩

/-- Point-evaluation instance witnessing non-vacuity of `SurfaceIntegralFunctional Sigma` on every
inhabited compact topological space `Sigma`. -/
def ofPointEval {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (pzero : Sigma) : SurfaceIntegralFunctional Sigma where
  int := fun f => f.1 pzero
  map_add_sub := fun _ _ => rfl
  map_const_mul_sub := fun _ _ => rfl
  nonneg_of_pointwise_sub := fun _ h => h pzero

theorem eval_congr {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p : Sigma, f p = g p) :
    I.eval f hf = I.eval g hg := by
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem map_add {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hab : Continuous (fun p => f p + g p)} :
    I.eval (fun p => f p + g p) hab = I.eval f hf + I.eval g hg :=
  I.map_add_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_const_mul {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (c : ℝ) (f : Sigma → ℝ) (hf : Continuous f)
    {hcf : Continuous (fun p => c * f p)} :
    I.eval (fun p => c * f p) hcf = c * I.eval f hf :=
  I.map_const_mul_sub c ⟨f, hf⟩

theorem nonneg_of_pointwise {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    (h : ∀ p : Sigma, 0 ≤ f p) :
    0 ≤ I.eval f hf :=
  I.nonneg_of_pointwise_sub ⟨f, hf⟩ h

theorem map_zero {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) :
    I.eval (fun _ => (0 : ℝ)) continuous_const = 0 := by
  have h := I.map_const_mul 0 (fun _ => (0 : ℝ)) continuous_const
    (hcf := continuous_const.mul continuous_const)
  have hc : I.eval (fun _ => (0 : ℝ) * 0) (continuous_const.mul continuous_const) =
      I.eval (fun _ => (0 : ℝ)) continuous_const :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_neg {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f : Sigma → ℝ) (hf : Continuous f)
    {hnf : Continuous (fun p => -f p)} :
    I.eval (fun p => -f p) hnf = -I.eval f hf := by
  have h := I.map_const_mul (-1 : ℝ) f hf (hcf := continuous_const.mul hf)
  have hc : I.eval (fun p => (-1 : ℝ) * f p) (continuous_const.mul hf) =
      I.eval (fun p => -f p) hnf :=
    I.eval_congr _ _ (fun _ => by ring)
  linarith

theorem map_sub {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {hs : Continuous (fun p => f p - g p)} :
    I.eval (fun p => f p - g p) hs = I.eval f hf - I.eval g hg := by
  have hc : I.eval (fun p => f p - g p) hs =
      I.eval (fun p => f p + (-g p)) (hf.add hg.neg) :=
    I.eval_congr _ _ (fun _ => by ring)
  rw [hc, I.map_add f (fun p => -g p) hf hg.neg, I.map_neg g hg]
  ring

theorem mono {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {f g : Sigma → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ p : Sigma, f p ≤ g p) :
    I.eval f hf ≤ I.eval g hg := by
  have hnn : 0 ≤ I.eval (fun p => g p - f p) (hg.sub hf) :=
    I.nonneg_of_pointwise (fun p => g p - f p) (hg.sub hf)
      (fun p => sub_nonneg.mpr (hfg p))
  rw [I.map_sub g f hg hf] at hnn
  linarith

end SurfaceIntegralFunctional

lemma continuous_vecNormSq_of_coord {Sigma : Type*} [TopologicalSpace Sigma] {m : ℕ}
    {v : Sigma → Fin m → ℝ} (hv : ∀ i : Fin m, Continuous (fun p => v p i)) :
    Continuous (fun p => vecNormSq (v p)) := by
  unfold vecNormSq
  exact continuous_finsetSum Finset.univ (fun i _ => (hv i).pow 2)

/-- **Zero-Calculus Concave Endpoint Minimum**:
For `B ≥ 0`, any function `η(y) = √(A + E * y - B * y²) - C * y - D` whose radicand is nonnegative
at the endpoints `y₀ ≤ y₁` satisfies `min (η y₀) (η y₁) ≤ η y` for every `y ∈ [y₀, y₁]`. -/
theorem concave_sqrt_quad_endpoint_min {A E B C D yzero yone y : ℝ}
    (hB : 0 ≤ B) (hy : y ∈ Set.Icc yzero yone)
    (hrad_zero : 0 ≤ A + E * yzero - B * yzero ^ 2)
    (hrad_one : 0 ≤ A + E * yone - B * yone ^ 2) :
    min (Real.sqrt (A + E * yzero - B * yzero ^ 2) - C * yzero - D)
        (Real.sqrt (A + E * yone - B * yone ^ 2) - C * yone - D) ≤
      Real.sqrt (A + E * y - B * y ^ 2) - C * y - D := by
  rcases eq_or_lt_of_le (le_trans hy.1 hy.2) with hEq | hlt
  · have hy_eq : y = yzero := by linarith [hy.1, hy.2, hEq]
    subst hy_eq
    rw [← hEq, min_self]
  · set t := (y - yzero) / (yone - yzero)
    have hden_pos : 0 < yone - yzero := sub_pos.mpr hlt
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hden_pos)
    have h1t_nn : 0 ≤ 1 - t := by
      have hsub : 1 - t = (yone - y) / (yone - yzero) := by
        dsimp [t]; field_simp [ne_of_gt hden_pos]; ring
      rw [hsub]
      exact div_nonneg (sub_nonneg.mpr hy.2) (le_of_lt hden_pos)
    have hy_conv : y = (1 - t) * yzero + t * yone := by
      dsimp [t]; field_simp [ne_of_gt hden_pos]; ring
    set R₀ := A + E * yzero - B * yzero ^ 2
    set R₁ := A + E * yone - B * yone ^ 2
    set Ry := A + E * y - B * y ^ 2
    have hR_conc : (1 - t) * R₀ + t * R₁ ≤ Ry := by
      have hid : Ry - ((1 - t) * R₀ + t * R₁) = B * t * (1 - t) * (yone - yzero) ^ 2 := by
        dsimp [Ry, R₀, R₁]
        rw [hy_conv]
        ring
      have hnn : 0 ≤ B * t * (1 - t) * (yone - yzero) ^ 2 := by positivity
      linarith
    have hsqrt_conc :
        (1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁ ≤ Real.sqrt Ry := by
      have hcomb_nn : 0 ≤ (1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁ := by positivity
      have hsq_le :
          ((1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁) ^ 2 ≤ (1 - t) * R₀ + t * R₁ := by
        have hdiff :
            ((1 - t) * R₀ + t * R₁) - ((1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁) ^ 2 =
              t * (1 - t) * (Real.sqrt R₀ - Real.sqrt R₁) ^ 2 := by
          have hs0 : (Real.sqrt R₀) ^ 2 = R₀ := Real.sq_sqrt hrad_zero
          have hs1 : (Real.sqrt R₁) ^ 2 = R₁ := Real.sq_sqrt hrad_one
          nlinarith [hs0, hs1]
        have hnn : 0 ≤ t * (1 - t) * (Real.sqrt R₀ - Real.sqrt R₁) ^ 2 := by positivity
        linarith
      calc
        (1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁
          = Real.sqrt (((1 - t) * Real.sqrt R₀ + t * Real.sqrt R₁) ^ 2) :=
              (Real.sqrt_sq hcomb_nn).symm
        _ ≤ Real.sqrt Ry := Real.sqrt_le_sqrt (le_trans hsq_le hR_conc)
    set v₀ := Real.sqrt R₀ - C * yzero - D
    set v₁ := Real.sqrt R₁ - C * yone - D
    have hlin_comb : (1 - t) * v₀ + t * v₁ ≤ Real.sqrt Ry - C * y - D := by
      dsimp [v₀, v₁]
      rw [hy_conv]
      linarith
    have hmin_le : min v₀ v₁ ≤ (1 - t) * v₀ + t * v₁ := by
      have h0 : (1 - t) * min v₀ v₁ ≤ (1 - t) * v₀ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h1t_nn
      have h1 : t * min v₀ v₁ ≤ t * v₁ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht_nn
      linarith
    exact le_trans hmin_le hlin_comb

/-- **Zero-Calculus Convex Endpoint Maximum**:
For `K ≥ 0`, any function `h(u) = C * u + D - K * √(A * u + B)` with nonnegative radicand at
`u₀ ≤ u₁` satisfies `h u ≤ max (h u₀) (h u₁)` for every `u ∈ [u₀, u₁]`. -/
theorem convex_neg_sqrt_linear_endpoint_max {A B C D K uzero uone u : ℝ}
    (hK : 0 ≤ K) (hu : u ∈ Set.Icc uzero uone)
    (hrad_zero : 0 ≤ A * uzero + B) (hrad_one : 0 ≤ A * uone + B) :
    C * u + D - K * Real.sqrt (A * u + B) ≤
      max (C * uzero + D - K * Real.sqrt (A * uzero + B))
          (C * uone + D - K * Real.sqrt (A * uone + B)) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [zero_mul, sub_zero]
    rcases le_or_gt 0 C with hC | hC
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_left hu.2 hC]) (le_max_right _ _)
    · exact le_trans (by linarith [mul_le_mul_of_nonpos_left hu.1 (le_of_lt hC)])
        (le_max_left _ _)
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hconc := concave_sqrt_quad_endpoint_min
      (A := B) (E := A) (B := 0) (C := C / K) (D := D / K)
      (yzero := uzero) (yone := uone) (y := u)
      (le_refl 0) hu
      (by linarith) (by linarith)
    simp only [zero_mul, sub_zero] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hK
    have hmin_neg :
        K * min (Real.sqrt (B + A * uzero) - C / K * uzero - D / K)
                (Real.sqrt (B + A * uone) - C / K * uone - D / K) =
          -max (C * uzero + D - K * Real.sqrt (A * uzero + B))
               (C * uone + D - K * Real.sqrt (A * uone + B)) := by
      have he0 :
          K * (Real.sqrt (B + A * uzero) - C / K * uzero - D / K) =
            -(C * uzero + D - K * Real.sqrt (A * uzero + B)) := by
        have hadd0 : B + A * uzero = A * uzero + B := add_comm _ _
        rw [hadd0]
        field_simp [ne_of_gt hK_pos]
        ring
      have he1 :
          K * (Real.sqrt (B + A * uone) - C / K * uone - D / K) =
            -(C * uone + D - K * Real.sqrt (A * uone + B)) := by
        have hadd1 : B + A * uone = A * uone + B := add_comm _ _
        rw [hadd1]
        field_simp [ne_of_gt hK_pos]
        ring
      rcases le_total
        (Real.sqrt (B + A * uzero) - C / K * uzero - D / K)
        (Real.sqrt (B + A * uone) - C / K * uone - D / K) with hle | hle
      · rw [min_eq_left hle, he0]
        have hmul_le := mul_le_mul_of_nonneg_left hle hK
        rw [he0, he1] at hmul_le
        have hge :
            C * uone + D - K * Real.sqrt (A * uone + B) ≤
              C * uzero + D - K * Real.sqrt (A * uzero + B) := by
          linarith
        rw [max_eq_left hge]
      · rw [min_eq_right hle, he1]
        have hmul_le := mul_le_mul_of_nonneg_left hle hK
        rw [he1, he0] at hmul_le
        have hge :
            C * uzero + D - K * Real.sqrt (A * uzero + B) ≤
              C * uone + D - K * Real.sqrt (A * uone + B) := by
          linarith
        rw [max_eq_right hge]
    have hey :
        K * (Real.sqrt (B + A * u) - C / K * u - D / K) =
          -(C * u + D - K * Real.sqrt (A * u + B)) := by
      have haddu : B + A * u = A * u + B := add_comm _ _
      rw [haddu]
      field_simp [ne_of_gt hK_pos]
      ring
    rw [hmin_neg, hey] at hmul
    linarith

/-! ## Section: First-Principles Pointwise Boundary Hessian Jump Inequalities -/

/-- Sharp trace-free quartic principal-curvature variance constant
`q_{var}(m) = (m - 2)² / (m * (m - 1))` from `HarmonicKatoAndCurvatureAlgebra`, strictly smaller
by `1 / m` than Zhao's `(m² - 3 m + 3) / (m * (m - 1))` (`arXiv:2603.20890v1`, Lemma 4.5). -/
noncomputable def quarticCurvVarianceFactor (m : ℕ) : ℝ :=
  (((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))

lemma quarticCurvVarianceFactor_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ quarticCurvVarianceFactor m ∧ quarticCurvVarianceFactor m < 1 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  unfold quarticCurvVarianceFactor
  exact ⟨div_nonneg (sq_nonneg _) (le_of_lt hden), (div_lt_one hden).mpr (by nlinarith)⟩

/-- **First-Principles Pointwise Mixed Normal-Tangential Hessian Jump Bound**
(deriving Zhao `arXiv:2603.20890v1`, Lemma 4.4 from `traceFree_principalCurv_max_sq_bound`):
For minimal principal curvatures `μ : Fin m → ℝ` (`∑ i, μ i = 0`) and normal-tangential Hessian
vectors `du dv : Fin m → ℝ`,
`5 * ε * ∑ i, μ i * ((dv i)² - (du i)²) ≤
  ∑ i, (du i + dv i)² + (25 / 4) * ε² * (((m - 1) / m) * ‖μ‖²) * ∑ i, (du i - dv i)²`. -/
theorem pointwise_mixed_hessian_jump_bound {m : ℕ} (hm : 2 ≤ m)
    (mu : Fin m → ℝ) (hmu : ∑ i : Fin m, mu i = 0)
    (du dv : Fin m → ℝ) (eps : ℝ) :
    5 * eps * (∑ i : Fin m, mu i * ((dv i) ^ 2 - (du i) ^ 2)) ≤
      (∑ i : Fin m, (du i + dv i) ^ 2) +
        (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
          (∑ i : Fin m, (du i - dv i) ^ 2) := by
  have hm1 : 1 ≤ m := by omega
  rw [Finset.mul_sum]
  have hpt :
      ∀ i ∈ (Finset.univ : Finset (Fin m)),
        5 * eps * (mu i * ((dv i) ^ 2 - (du i) ^ 2)) ≤
          (du i + dv i) ^ 2 +
            (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
              (du i - dv i) ^ 2 := by
    intro i _
    have hmu_sq := traceFree_principalCurv_max_sq_bound hm1 mu hmu i
    have hyoung :
        5 * eps * (mu i * ((dv i) ^ 2 - (du i) ^ 2)) ≤
          (du i + dv i) ^ 2 + (25 / 4 : ℝ) * eps ^ 2 * (mu i) ^ 2 * (du i - dv i) ^ 2 := by
      have hsq : 0 ≤ ((du i + dv i) - (5 / 2 : ℝ) * eps * mu i * (dv i - du i)) ^ 2 := sq_nonneg _
      linarith
    have hfac_nn : 0 ≤ (25 / 4 : ℝ) * eps ^ 2 * (du i - dv i) ^ 2 := by positivity
    have hup :
        (25 / 4 : ℝ) * eps ^ 2 * (mu i) ^ 2 * (du i - dv i) ^ 2 ≤
          (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
            (du i - dv i) ^ 2 := by
      have hm2 := mul_le_mul_of_nonneg_left hmu_sq hfac_nn
      linarith
    linarith
  calc
    (∑ i : Fin m, 5 * eps * (mu i * ((dv i) ^ 2 - (du i) ^ 2)))
      ≤ ∑ i : Fin m, ((du i + dv i) ^ 2 +
          (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
            (du i - dv i) ^ 2) := Finset.sum_le_sum hpt
    _ = (∑ i : Fin m, (du i + dv i) ^ 2) +
          (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
            (∑ i : Fin m, (du i - dv i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **First-Principles Upgraded Tangential Hessian Jump Bound**
(strictly improving Zhao `arXiv:2603.20890v1`, Lemma 4.5 by `1 / m` in the quartic curvature term,
without auxiliary `β`-splitting):
For minimal principal curvatures `μ : Fin m → ℝ` (`∑ i, μ i = 0`) and boundary tangential Hessians
`Hu Hv : Fin m → Fin m → ℝ` satisfying Gauss-Codazzi `Hu i j - Hv i j = δ_{ij} μ_i jump` and
`∑ i, (Hu i i + Hv i i) = -2 λ₁ fp`, with `ε ≥ 0` and `λ₁ ≥ 0`:
`ε * ∑ i, ∑ j, μ i * ((Hv i j)² - (Hu i j)²) + 2 * ε * λ₁ * fp * (∑ i, μ i * (Hu i i - Hv i i))
  ≤ (1 / 2) * ∑ i, ∑ j, (Hu i j + Hv i j)² - (2 * λ₁² / m) * fp²
    + (ε² / 2) * quarticCurvVarianceFactor m * (‖μ‖²)² * jump²
    + 2 * ε * ((m + 1) / m) * λ₁ * ‖μ‖² * |fp * jump|`. -/
theorem pointwise_tangential_hessian_jump_bound {m : ℕ} (hm : 2 ≤ m)
    (mu : Fin m → ℝ) (hmu : ∑ i : Fin m, mu i = 0)
    (Hu Hv : Fin m → Fin m → ℝ)
    {eps lamOne fp jump : ℝ} (heps : 0 ≤ eps) (hlam : 0 ≤ lamOne)
    (hdiff : ∀ i j : Fin m, Hu i j - Hv i j = if i = j then mu i * jump else 0)
    (htr : ∑ i : Fin m, (Hu i i + Hv i i) = -2 * lamOne * fp) :
    eps * (∑ i : Fin m, ∑ j : Fin m, mu i * ((Hv i j) ^ 2 - (Hu i j) ^ 2)) +
        2 * eps * lamOne * fp * (∑ i : Fin m, mu i * (Hu i i - Hv i i)) ≤
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) -
        (2 * lamOne ^ 2 / (m : ℝ)) * fp ^ 2 +
        (eps ^ 2 / 2) * (quarticCurvVarianceFactor m * (vecNormSq mu) ^ 2) * jump ^ 2 +
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * lamOne * vecNormSq mu * |fp * jump| := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  let M : Fin m → Fin m → ℝ := fun i j =>
    (Hu i j + Hv i j) + (if i = j then (2 * lamOne * fp) / (m : ℝ) else 0)
  have hMtr : ∑ i : Fin m, M i i = 0 := by
    have hdiag : ∀ i : Fin m, M i i = (Hu i i + Hv i i) + (2 * lamOne * fp) / (m : ℝ) := by
      intro i; simp [M]
    rw [Finset.sum_congr rfl (fun i _ => hdiag i), Finset.sum_add_distrib, htr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
    ring
  have href := refined_traceFree_hessian_jump_bound hm mu hmu M hMtr eps jump
  -- Relate ∑_{i,j} M_{ij}² to ∑_{i,j} (Hu_{ij} + Hv_{ij})² - (4 λ₁² / m) fp².
  have hM_sq :
      (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2) =
        (∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) -
          (4 * lamOne ^ 2 / (m : ℝ)) * fp ^ 2 := by
    set c := (2 * lamOne * fp) / (m : ℝ)
    have hrow :
        ∀ i : Fin m,
          (∑ j : Fin m, (M i j) ^ 2) =
            (∑ j : Fin m, (Hu i j + Hv i j) ^ 2) + 2 * c * (Hu i i + Hv i i) + c ^ 2 := by
      intro i
      have hpt :
          ∀ j : Fin m,
            (M i j) ^ 2 =
              (Hu i j + Hv i j) ^ 2 +
                (if i = j then 2 * c * (Hu i i + Hv i i) + c ^ 2 else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [M, c]; ring
        · simp [M, hij]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hite :
          (∑ j : Fin m, if i = j then 2 * c * (Hu i i + Hv i i) + c ^ 2 else 0) =
            2 * c * (Hu i i + Hv i i) + c ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff :
            ∑ j ∈ Finset.univ.erase i,
              (if i = j then 2 * c * (Hu i i + Hv i i) + c ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp [(Finset.ne_of_mem_erase hj).symm]
        rw [hoff, add_zero]; simp
      rw [hite]; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, htr, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    dsimp [c]
    field_simp [hm_ne]
    ring
  -- Relate the LHS sum to M plus the trace contribution (2 / m + 2) * ε * λ₁ * ‖μ‖² * fp * jump.
  have hlhs_decomp :
      (∑ i : Fin m, ∑ j : Fin m, mu i * ((Hv i j) ^ 2 - (Hu i j) ^ 2)) =
        (∑ i : Fin m, ∑ j : Fin m,
          mu i * M i j * (-(if i = j then mu i * jump else 0))) +
        ((2 * lamOne * fp) / (m : ℝ)) * vecNormSq mu * jump := by
    set c := (2 * lamOne * fp) / (m : ℝ)
    have hrow :
        ∀ i : Fin m,
          (∑ j : Fin m, mu i * ((Hv i j) ^ 2 - (Hu i j) ^ 2)) =
            (∑ j : Fin m, mu i * M i j * (-(if i = j then mu i * jump else 0))) +
              c * (mu i) ^ 2 * jump := by
      intro i
      have hpt :
          ∀ j : Fin m,
            mu i * ((Hv i j) ^ 2 - (Hu i j) ^ 2) =
              mu i * M i j * (-(if i = j then mu i * jump else 0)) +
                (if i = j then c * (mu i) ^ 2 * jump else 0) := by
        intro j
        have h1 : (Hv i j) ^ 2 - (Hu i j) ^ 2 = (Hu i j + Hv i j) * (-(Hu i j - Hv i j)) := by ring
        rw [h1, hdiff i j]
        by_cases hij : i = j
        · subst hij; simp [M, c]; ring
        · simp [M, hij]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hite :
          (∑ j : Fin m, if i = j then c * (mu i) ^ 2 * jump else 0) = c * (mu i) ^ 2 * jump := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then c * (mu i) ^ 2 * jump else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp [(Finset.ne_of_mem_erase hj).symm]
        rw [hoff, add_zero]; simp
      rw [hite]
    have hc_sum : (∑ i : Fin m, c * (mu i) ^ 2 * jump) = c * vecNormSq mu * jump := by
      unfold vecNormSq
      have hp : ∀ i : Fin m, c * (mu i) ^ 2 * jump = (c * jump) * (mu i) ^ 2 := fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, hc_sum]
  have hdiag_diff :
      (∑ i : Fin m, mu i * (Hu i i - Hv i i)) = vecNormSq mu * jump := by
    unfold vecNormSq
    have hp : ∀ i : Fin m, mu i * (Hu i i - Hv i i) = jump * (mu i) ^ 2 := by
      intro i; rw [hdiff i i]; simp; ring
    simp_rw [hp, ← Finset.mul_sum]
    ring
  rw [hlhs_decomp, hdiag_diff]
  have hcross_le :
      eps * (((2 * lamOne * fp) / (m : ℝ)) * vecNormSq mu * jump) +
          2 * eps * lamOne * fp * (vecNormSq mu * jump) ≤
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * lamOne * vecNormSq mu * |fp * jump| := by
    have hrew :
        eps * (((2 * lamOne * fp) / (m : ℝ)) * vecNormSq mu * jump) +
            2 * eps * lamOne * fp * (vecNormSq mu * jump) =
          (2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * lamOne * vecNormSq mu) * (fp * jump) := by
      field_simp [hm_ne]
      ring
    rw [hrew]
    have hcoeff_nn : 0 ≤ 2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * lamOne * vecNormSq mu :=
      mul_nonneg (by positivity) (vecNormSq_nonneg mu)
    exact mul_le_mul_of_nonneg_left (le_abs_self (fp * jump)) hcoeff_nn
  rw [hM_sq] at href
  unfold quarticCurvVarianceFactor at *
  have hmul_expand :
      eps * ((∑ i : Fin m, ∑ j : Fin m,
          mu i * M i j * (-(if i = j then mu i * jump else 0))) +
        ((2 * lamOne * fp) / (m : ℝ)) * vecNormSq mu * jump) =
      eps * (∑ i : Fin m, ∑ j : Fin m,
          mu i * M i j * (-(if i = j then mu i * jump else 0))) +
        eps * (((2 * lamOne * fp) / (m : ℝ)) * vecNormSq mu * jump) := by ring
  have hhalf_expand :
      (1 / 2 : ℝ) * ((∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) -
          (4 * lamOne ^ 2 / (m : ℝ)) * fp ^ 2) =
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) -
          (2 * lamOne ^ 2 / (m : ℝ)) * fp ^ 2 := by ring
  rw [hhalf_expand] at href
  rw [hmul_expand]
  linarith [href, hcross_le]

/-- **Cauchy-Schwarz Inequality for Any Continuous-Function `SurfaceIntegralFunctional`**:
`(∫_Σ f g)² ≤ (∫_Σ f²) * (∫_Σ g²)` for all continuous `f, g : Sigma → ℝ`. -/
theorem SurfaceIntegralFunctional.cauchy_schwarz
    {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (f g : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (I.eval (fun p => f p * g p) (hf.mul hg)) ^ 2 ≤
      I.eval (fun p => (f p) ^ 2) (hf.pow 2) * I.eval (fun p => (g p) ^ 2) (hg.pow 2) := by
  have hf2 : Continuous (fun p => (f p) ^ 2) := hf.pow 2
  have hg2 : Continuous (fun p => (g p) ^ 2) := hg.pow 2
  have hfg : Continuous (fun p => f p * g p) := hf.mul hg
  set A := I.eval (fun p => (f p) ^ 2) hf2
  set B := I.eval (fun p => f p * g p) hfg
  set C := I.eval (fun p => (g p) ^ 2) hg2
  have hA_nn : 0 ≤ A := I.nonneg_of_pointwise _ hf2 (fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hsq_cont : Continuous (fun p => (t * f p - g p) ^ 2) :=
      ((continuous_const.mul hf).sub hg).pow 2
    have hnn : 0 ≤ I.eval (fun p => (t * f p - g p) ^ 2) hsq_cont :=
      I.nonneg_of_pointwise _ hsq_cont (fun _ => sq_nonneg _)
    have hc1 : Continuous (fun p => t ^ 2 * (f p) ^ 2) := continuous_const.mul hf2
    have hc2 : Continuous (fun p => (-2 * t) * (f p * g p)) := continuous_const.mul hfg
    have hc12 : Continuous (fun p => t ^ 2 * (f p) ^ 2 + (-2 * t) * (f p * g p)) := hc1.add hc2
    have hcomb_cont :
        Continuous (fun p => (t ^ 2 * (f p) ^ 2 + (-2 * t) * (f p * g p)) + (g p) ^ 2) :=
      hc12.add hg2
    have hcongr :
        I.eval (fun p => (t * f p - g p) ^ 2) hsq_cont =
          I.eval (fun p => (t ^ 2 * (f p) ^ 2 + (-2 * t) * (f p * g p)) + (g p) ^ 2) hcomb_cont :=
      I.eval_congr _ _ (fun _ => by ring)
    rw [hcongr,
      I.map_add _ _ hc12 hg2,
      I.map_add _ _ hc1 hc2,
      I.map_const_mul (t ^ 2) _ hf2,
      I.map_const_mul (-2 * t) _ hfg] at hnn
    dsimp [A, B, C]
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0] at hquad
    have hB0 : B = 0 := by
      by_contra hBne
      have hspec := hquad ((C + 1) / (2 * B))
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hBne]
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have hspec := hquad (B / A)
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hmul := mul_le_mul_of_nonneg_left hspec (le_of_lt hA_pos)
    have hid : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_ne]
      ring
    linarith

/-- Upgraded pointwise profile
`η_{new}(m, λ₁, Λ, ε; y) =
  √(2 λ₁ (1 - (25 / 4) ((m - 1) / m) Λ² ε²) + y (1 - q_{var}(m) ε² y)) - √((m + 1) / m) ε y`. -/
noncomputable def thirdOrderEtaProfile (m : ℕ) (lamOne Lam eps y : ℝ) : ℝ :=
  Real.sqrt
    (2 * lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) +
      y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) -
    Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * eps * y

/-- **Pointwise Boundary Parallelogram & Jump Inequality**:
Combines the Gauss-Codazzi boundary Hessian norm decomposition (`|D²u|² + |D²v|²`) with
`pointwise_mixed_hessian_jump_bound` and `pointwise_tangential_hessian_jump_bound`. -/
theorem pointwise_boundary_hessian_parallelogram_bound {m : ℕ} (hm : 2 ≤ m)
    (mu : Fin m → ℝ) (hmu : ∑ i : Fin m, mu i = 0)
    (Hu Hv : Fin m → Fin m → ℝ) (du dv : Fin m → ℝ)
    {eps lamOne fp jump Lam : ℝ} (heps : 0 ≤ eps) (hlam : 0 ≤ lamOne)
    (hcurv_le : vecNormSq mu ≤ Lam ^ 2)
    (hdiff : ∀ i j : Fin m, Hu i j - Hv i j = if i = j then mu i * jump else 0)
    (htr : ∑ i : Fin m, (Hu i i + Hv i i) = -2 * lamOne * fp) :
    (2 * (((m : ℝ) + 1) / (m : ℝ)) * lamOne ^ 2) * fp ^ 2 +
        (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) *
          (∑ i : Fin m, (du i - dv i) ^ 2) +
        ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq mu) *
          vecNormSq mu * jump ^ 2 -
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * lamOne * vecNormSq mu * |fp * jump| ≤
      ((∑ i : Fin m, ∑ j : Fin m, ((Hu i j) ^ 2 + (Hv i j) ^ 2)) +
          2 * (∑ i : Fin m, ((du i) ^ 2 + (dv i) ^ 2)) +
          2 * (lamOne * fp) ^ 2) -
        (5 * eps * (∑ i : Fin m, mu i * ((dv i) ^ 2 - (du i) ^ 2)) +
          eps * (∑ i : Fin m, ∑ j : Fin m, mu i * ((Hv i j) ^ 2 - (Hu i j) ^ 2)) +
          2 * eps * lamOne * fp * (∑ i : Fin m, mu i * (Hu i i - Hv i i))) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hmix := pointwise_mixed_hessian_jump_bound hm mu hmu du dv eps
  have htan := pointwise_tangential_hessian_jump_bound hm mu hmu Hu Hv heps hlam hdiff htr
  -- Parallelogram identity for mixed normal-tangential vectors:
  have hpar_vec :
      2 * (∑ i : Fin m, ((du i) ^ 2 + (dv i) ^ 2)) =
        (∑ i : Fin m, (du i + dv i) ^ 2) + (∑ i : Fin m, (du i - dv i) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  -- Parallelogram identity for tangential matrices:
  have hpar_mat :
      (∑ i : Fin m, ∑ j : Fin m, ((Hu i j) ^ 2 + (Hv i j) ^ 2)) =
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) +
          (1 / 2 : ℝ) * vecNormSq mu * jump ^ 2 := by
    have hdiff_sq :
        (∑ i : Fin m, ∑ j : Fin m, (Hu i j - Hv i j) ^ 2) = vecNormSq mu * jump ^ 2 := by
      have hrow : ∀ i : Fin m, (∑ j : Fin m, (Hu i j - Hv i j) ^ 2) = (mu i) ^ 2 * jump ^ 2 := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, (Hu i j - Hv i j) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          rw [hdiff i j]
          simp [(Finset.ne_of_mem_erase hj).symm]
        rw [hoff, add_zero, hdiff i i]
        simp
        ring
      simp_rw [hrow, ← Finset.sum_mul]
      rfl
    have hsum_id :
        (∑ i : Fin m, ∑ j : Fin m, ((Hu i j) ^ 2 + (Hv i j) ^ 2)) =
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (Hu i j + Hv i j) ^ 2) +
            (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (Hu i j - Hv i j) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hsum_id, hdiff_sq]
    ring
  have hgrad_le :
      (25 / 4 : ℝ) * eps ^ 2 * ((((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu) *
          (∑ i : Fin m, (du i - dv i) ^ 2) ≤
        ((25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) *
          (∑ i : Fin m, (du i - dv i) ^ 2) := by
    have hvec_nn : 0 ≤ ∑ i : Fin m, (du i - dv i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcoeff_nn : 0 ≤ (25 / 4 : ℝ) * eps ^ 2 * (((m : ℝ) - 1) / (m : ℝ)) :=
      mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
    have hm1 := mul_le_mul_of_nonneg_left hcurv_le hcoeff_nn
    have hm2 := mul_le_mul_of_nonneg_right hm1 hvec_nn
    linarith
  have hfp_id :
      2 * (lamOne * fp) ^ 2 + (2 * lamOne ^ 2 / (m : ℝ)) * fp ^ 2 =
        (2 * (((m : ℝ) + 1) / (m : ℝ)) * lamOne ^ 2) * fp ^ 2 := by
    field_simp [hm_ne]
  rw [hpar_vec, hpar_mat]
  linarith [hmix, htan, hgrad_le, hfp_id]

/-! ## Section: Slice-Integrated Focal-Tube Three-Jet Trace Bridge & Two-Domain Conditional Model -/

lemma continuous_matFrobSq_of_coord {Sigma : Type*} [TopologicalSpace Sigma] {d : ℕ}
    {S : Sigma → Fin d → Fin d → ℝ}
    (hS : ∀ i j : Fin d, Continuous (fun p => S p i j)) :
    Continuous (fun p => matFrobSq (S p)) := by
  unfold matFrobSq
  exact continuous_finsetSum Finset.univ (fun i _ =>
    continuous_finsetSum Finset.univ (fun j _ => (hS i j).pow 2))

lemma continuous_threeTensorFrobSq_of_coord {Sigma : Type*} [TopologicalSpace Sigma] {d : ℕ}
    {T : Sigma → Fin d → Fin d → Fin d → ℝ}
    (hT : ∀ i j k : Fin d, Continuous (fun p => T p i j k)) :
    Continuous (fun p => threeTensorFrobSq (T p)) := by
  unfold threeTensorFrobSq
  exact continuous_finsetSum Finset.univ (fun i _ =>
    continuous_finsetSum Finset.univ (fun j _ =>
      continuous_finsetSum Finset.univ (fun k _ => (hT i j k).pow 2)))

lemma continuous_matContractNorm_of_coord {Sigma : Type*} [TopologicalSpace Sigma] {d : ℕ}
    {S : Sigma → Fin d → Fin d → ℝ}
    {T : Sigma → Fin d → Fin d → Fin d → ℝ}
    (hS : ∀ i j : Fin d, Continuous (fun p => S p i j))
    (hT : ∀ i j k : Fin d, Continuous (fun p => T p i j k)) :
    Continuous (fun p => 2 * Real.sqrt (vecNormSq (matContractThreeTensor (S p) (T p)))) := by
  have hcoord : ∀ k : Fin d, Continuous (fun p => matContractThreeTensor (S p) (T p) k) := by
    intro k
    unfold matContractThreeTensor
    exact continuous_finsetSum Finset.univ (fun i _ =>
      continuous_finsetSum Finset.univ (fun j _ => (hS i j).mul (hT i j k)))
  exact continuous_const.mul (continuous_vecNormSq_of_coord hcoord).sqrt

lemma SurfaceIntegralFunctional.map_linear3
    {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (a b c : ℝ) (f g h : Sigma → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {habc : Continuous (fun p => (a * f p + b * g p) + c * h p)} :
    I.eval (fun p => (a * f p + b * g p) + c * h p) habc =
      a * I.eval f hf + b * I.eval g hg + c * I.eval h hh := by
  rw [I.map_add (fun p => a * f p + b * g p) (fun p => c * h p)
        ((continuous_const.mul hf).add (continuous_const.mul hg))
        (continuous_const.mul hh) (hab := habc),
      I.map_add (fun p => a * f p) (fun p => b * g p)
        (continuous_const.mul hf) (continuous_const.mul hg),
      I.map_const_mul a f hf,
      I.map_const_mul b g hg,
      I.map_const_mul c h hh]

/-- Spatially slice-integrated two-sided focal-tube radial coarea and ambient `(m + 1)`-dimensional
harmonic 2-jet/3-jet slice profile on `[0, dzero]` (`parallelTubeFactor m curvMax dzero = 0`)
parameterized over the compact slice space `Sigma` (`Σ^r_±` parameterized via normal exponential
maps `p ↦ exp_p(± r n(p))` with positive continuous-function slice surface-integral functionals
`sliceSurfPlus r` and `sliceSurfMinus r`):
- `sliceHess(r)` models `∫_{Σ^r_+} |D²u|² + ∫_{Σ^r_-} |D²v|² ≥ 0` with boundary trace
  `boundaryHessTrace ≤ sliceHess(0)` and cumulative integral `sliceHessInt(dzero) ≤ hessEnergy`,
- `Su r p, Sv r p` are spatially varying continuous ambient trace-free symmetric two-jet fields on
  `Sigma` (`IsTraceFreeSymmMat`) and `Tu r p, Tv r p` are spatially varying continuous sphere
  harmonic three-jet fields `(∇_k Hess u)_{i j}`, `(∇_k Hess v)_{i j}` with positive geometric
  gradients `gu r p = +∇ u`, `gv r p = +∇ v` (`IsSphereHarmonicThreeJet`) whose coarea radial
  derivatives `IS', IT', IG'` are the genuine slice integrals of `|S|²`, `|T|²`, and `|g|²` under
  `sliceSurfPlus r` and `sliceSurfMinus r`, bounded at `dzero` by `hessEnergy`, `thirdJetEnergy`,
  and `dirichletEnergy`,
- and `-sliceHessDeriv r` satisfies the parallel-hypersurface divergence/coarea radial ODE with
  `sliceRadialGrad r` bounded by the slice integrals of the pointwise contractions
  `2 ‖Su r p : Tu r p‖` and `2 ‖Sv r p : Tv r p‖` under `sliceSurfPlus r` and `sliceSurfMinus r`.
Neither `telescopingTubeTraceConst` nor `(m + 1 + 2 θ) / (m + 3)` is assumed in this structure;
their combined trace bound is derived conditionally on this slice-integrated coarea profile by
integrating `sphereHarmonicThreeJet_weighted_kato_young` pointwise over `Sigma` at each radius `r`
in `focalTube_threeJet_combined_trace_bound`. -/
structure FocalTubeTwoDomainThreeJetSliceProfile
    (m : ℕ) (Sigma : Type*) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (curvMax boundaryHessTrace hessEnergy thirdJetEnergy dirichletEnergy : ℝ) where
  dzero : ℝ
  sliceSurfPlus : ℝ → SurfaceIntegralFunctional Sigma
  sliceSurfMinus : ℝ → SurfaceIntegralFunctional Sigma
  sliceHess : ℝ → ℝ
  sliceHessDeriv : ℝ → ℝ
  sliceHessInt : ℝ → ℝ
  sliceRadialGrad : ℝ → ℝ
  sliceRadialGradInt : ℝ → ℝ
  Su : ℝ → Sigma → Fin (m + 1) → Fin (m + 1) → ℝ
  Sv : ℝ → Sigma → Fin (m + 1) → Fin (m + 1) → ℝ
  Tu : ℝ → Sigma → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ
  Tv : ℝ → Sigma → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ
  gu : ℝ → Sigma → Fin (m + 1) → ℝ
  gv : ℝ → Sigma → Fin (m + 1) → ℝ
  hSuCont : ∀ (r : ℝ) (i j : Fin (m + 1)), Continuous (fun p => Su r p i j)
  hSvCont : ∀ (r : ℝ) (i j : Fin (m + 1)), Continuous (fun p => Sv r p i j)
  hTuCont : ∀ (r : ℝ) (i j k : Fin (m + 1)), Continuous (fun p => Tu r p i j k)
  hTvCont : ∀ (r : ℝ) (i j k : Fin (m + 1)), Continuous (fun p => Tv r p i j k)
  hGuCont : ∀ (r : ℝ) (i : Fin (m + 1)), Continuous (fun p => gu r p i)
  hGvCont : ∀ (r : ℝ) (i : Fin (m + 1)), Continuous (fun p => gv r p i)
  IS : ℝ → ℝ
  IT : ℝ → ℝ
  IG : ℝ → ℝ
  hDzeroNonneg : 0 ≤ dzero
  hPsiZero : parallelTubeFactor m curvMax dzero = 0
  hSinNonneg : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r
  hPsiPos : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m curvMax r
  hSliceInit : boundaryHessTrace ≤ sliceHess 0
  hSliceNonneg : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ sliceHess r
  hSliceGradNonneg : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ sliceRadialGrad r
  hSliceDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt sliceHess (sliceHessDeriv r) r
  hSliceIntDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt sliceHessInt (sliceHess r) r
  hSliceGradIntDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero,
    HasDerivAt sliceRadialGradInt (sliceRadialGrad r) r
  hSliceIntZero : sliceHessInt 0 = 0
  hSliceGradIntZero : sliceRadialGradInt 0 = 0
  hSliceIntLe : sliceHessInt dzero ≤ hessEnergy
  hSu : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, ∀ p : Sigma, IsTraceFreeSymmMat (Su r p)
  hSv : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, ∀ p : Sigma, IsTraceFreeSymmMat (Sv r p)
  hTu : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, ∀ p : Sigma, IsSphereHarmonicThreeJet (Tu r p) (gu r p)
  hTv : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, ∀ p : Sigma, IsSphereHarmonicThreeJet (Tv r p) (gv r p)
  hISZero : IS 0 = 0
  hITZero : IT 0 = 0
  hIGZero : IG 0 = 0
  hISDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero,
    HasDerivAt IS
      ((sliceSurfPlus r).eval (fun p => matFrobSq (Su r p))
          (continuous_matFrobSq_of_coord (hSuCont r)) +
        (sliceSurfMinus r).eval (fun p => matFrobSq (Sv r p))
          (continuous_matFrobSq_of_coord (hSvCont r))) r
  hITDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero,
    HasDerivAt IT
      ((sliceSurfPlus r).eval (fun p => threeTensorFrobSq (Tu r p))
          (continuous_threeTensorFrobSq_of_coord (hTuCont r)) +
        (sliceSurfMinus r).eval (fun p => threeTensorFrobSq (Tv r p))
          (continuous_threeTensorFrobSq_of_coord (hTvCont r))) r
  hIGDeriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero,
    HasDerivAt IG
      ((sliceSurfPlus r).eval (fun p => vecNormSq (gu r p))
          (continuous_vecNormSq_of_coord (hGuCont r)) +
        (sliceSurfMinus r).eval (fun p => vecNormSq (gv r p))
          (continuous_vecNormSq_of_coord (hGvCont r))) r
  hISLe : IS dzero ≤ hessEnergy
  hITLe : IT dzero ≤ thirdJetEnergy
  hIGLe : IG dzero ≤ dirichletEnergy
  hSliceGradContraction : ∀ r ∈ Set.Ioo (0 : ℝ) dzero,
    sliceRadialGrad r ≤
      (sliceSurfPlus r).eval
          (fun p => 2 * Real.sqrt (vecNormSq (matContractThreeTensor (Su r p) (Tu r p))))
          (continuous_matContractNorm_of_coord (hSuCont r) (hTuCont r)) +
        (sliceSurfMinus r).eval
          (fun p => 2 * Real.sqrt (vecNormSq (matContractThreeTensor (Sv r p) (Tv r p))))
          (continuous_matContractNorm_of_coord (hSvCont r) (hTvCont r))
  hRadialCoareaOde : ∀ r ∈ Set.Ioo (0 : ℝ) dzero,
    -sliceHessDeriv r ≤
      sliceRadialGrad r +
        ((((m : ℝ) + curvMax ^ 2) * Real.sin r) / parallelTubeFactor m curvMax r) * sliceHess r

/-- **Conditional Slice-Integrated Focal-Tube + Three-Jet Boundary Trace Bridge**:
Integrates the pointwise `(m + 1)`-dimensional harmonic three-jet Kato-Young inequality
`sphereHarmonicThreeJet_weighted_kato_young` (Module 1) over `Sigma` via `prof.sliceSurfPlus r` and
`prof.sliceSurfMinus r` at each radius `r ∈ (0, dzero)`, and composes the resulting integrated
coarea differential inequality with `sharpened_focal_tube_trace_theorem` (Module 2) across
`[0, dzero]` to derive the combined boundary Hessian trace inequality conditionally on
`FocalTubeTwoDomainThreeJetSliceProfile` for every `ε > 0` and `0 < θ ≤ 1`. -/
theorem focalTube_threeJet_combined_trace_bound
    {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma] (hm : 2 ≤ m)
    {curvMax boundaryHessTrace hessEnergy thirdJetEnergy dirichletEnergy : ℝ}
    (hLam : 0 ≤ curvMax) (hSimons : (m : ℝ) ≤ curvMax ^ 2)
    (prof : FocalTubeTwoDomainThreeJetSliceProfile
      m Sigma curvMax boundaryHessTrace hessEnergy thirdJetEnergy dirichletEnergy)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 < theta) (htheta_le : theta ≤ 1) :
    boundaryHessTrace ≤
      (telescopingTubeTraceConst m curvMax +
        (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) * hessEnergy +
      eps * thirdJetEnergy +
      eps * (1 / theta - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) * dirichletEnergy := by
  have hd : 2 ≤ m + 1 := by omega
  have htrace := sharpened_focal_tube_trace_theorem hm hLam prof.hDzeroNonneg
    prof.hPsiZero prof.hSinNonneg prof.hPsiPos
    prof.sliceHess prof.sliceHessDeriv prof.sliceHessInt
    prof.sliceRadialGradInt prof.sliceRadialGrad
    prof.hSliceNonneg prof.hSliceGradNonneg
    prof.hSliceDeriv prof.hSliceIntDeriv prof.hSliceGradIntDeriv
    prof.hSliceIntZero prof.hSliceGradIntZero prof.hRadialCoareaOde
  set cS := (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps
  set cG := eps * (1 / theta - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))
  let Kint : ℝ → ℝ := fun r => cS * prof.IS r + eps * prof.IT r + cG * prof.IG r
  let Kint' : ℝ → ℝ := fun r =>
    cS * ((prof.sliceSurfPlus r).eval (fun p => matFrobSq (prof.Su r p))
            (continuous_matFrobSq_of_coord (prof.hSuCont r)) +
          (prof.sliceSurfMinus r).eval (fun p => matFrobSq (prof.Sv r p))
            (continuous_matFrobSq_of_coord (prof.hSvCont r))) +
      eps * ((prof.sliceSurfPlus r).eval (fun p => threeTensorFrobSq (prof.Tu r p))
              (continuous_threeTensorFrobSq_of_coord (prof.hTuCont r)) +
            (prof.sliceSurfMinus r).eval (fun p => threeTensorFrobSq (prof.Tv r p))
              (continuous_threeTensorFrobSq_of_coord (prof.hTvCont r))) +
      cG * ((prof.sliceSurfPlus r).eval (fun p => vecNormSq (prof.gu r p))
              (continuous_vecNormSq_of_coord (prof.hGuCont r)) +
            (prof.sliceSurfMinus r).eval (fun p => vecNormSq (prof.gv r p))
              (continuous_vecNormSq_of_coord (prof.hGvCont r)))
  have hK_deriv : ∀ r ∈ Set.Icc (0 : ℝ) prof.dzero, HasDerivAt Kint (Kint' r) r := by
    intro r hr
    exact (((prof.hISDeriv r hr).const_mul cS).add
      ((prof.hITDeriv r hr).const_mul eps)).add ((prof.hIGDeriv r hr).const_mul cG)
  have hgrad_int_le : prof.sliceRadialGradInt prof.dzero ≤ Kint prof.dzero := by
    refine le_of_hasDerivAt_le_on_Icc prof.hDzeroNonneg
      prof.hSliceGradIntDeriv hK_deriv ?_ ?_
    · simp [Kint, prof.hSliceGradIntZero, prof.hISZero, prof.hITZero, prof.hIGZero]
    · intro r hr
      have hcast_cS :
          ((((m + 1 : ℕ) : ℝ) + 2 * theta) / (((m + 1 : ℕ) : ℝ) + 2)) / eps = cS := by
        dsimp [cS]; push_cast; ring
      have hcast_cG :
          eps * ((1 / theta - 1) *
            (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) + 2))) = cG := by
        dsimp [cG]; push_cast; ring
      have hcSu := continuous_matFrobSq_of_coord (prof.hSuCont r)
      have hcTu := continuous_threeTensorFrobSq_of_coord (prof.hTuCont r)
      have hcGu := continuous_vecNormSq_of_coord (prof.hGuCont r)
      have hcRhsU :
          Continuous (fun p =>
            (cS * matFrobSq (prof.Su r p) + eps * threeTensorFrobSq (prof.Tu r p)) +
              cG * vecNormSq (prof.gu r p)) :=
        ((continuous_const.mul hcSu).add (continuous_const.mul hcTu)).add (continuous_const.mul hcGu)
      have hintU :
          (prof.sliceSurfPlus r).eval
              (fun p => 2 * Real.sqrt (vecNormSq (matContractThreeTensor (prof.Su r p) (prof.Tu r p))))
              (continuous_matContractNorm_of_coord (prof.hSuCont r) (prof.hTuCont r)) ≤
            cS * (prof.sliceSurfPlus r).eval (fun p => matFrobSq (prof.Su r p)) hcSu +
              eps * (prof.sliceSurfPlus r).eval (fun p => threeTensorFrobSq (prof.Tu r p)) hcTu +
              cG * (prof.sliceSurfPlus r).eval (fun p => vecNormSq (prof.gu r p)) hcGu := by
        have hmono := (prof.sliceSurfPlus r).mono
          (continuous_matContractNorm_of_coord (prof.hSuCont r) (prof.hTuCont r)) hcRhsU
          (fun p => by
            have hku := sphereHarmonicThreeJet_weighted_kato_young hd
              (prof.Su r p) (prof.hSu r hr p) (prof.Tu r p) (prof.gu r p) (prof.hTu r hr p)
              heps htheta
            have hid :
                ((((m + 1 : ℕ) : ℝ) + 2 * theta) / (((m + 1 : ℕ) : ℝ) + 2)) / eps *
                    matFrobSq (prof.Su r p) +
                  eps * (threeTensorFrobSq (prof.Tu r p) +
                    (1 / theta - 1) *
                      (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) /
                        (((m + 1 : ℕ) : ℝ) + 2)) *
                      vecNormSq (prof.gu r p)) =
                (cS * matFrobSq (prof.Su r p) + eps * threeTensorFrobSq (prof.Tu r p)) +
                  cG * vecNormSq (prof.gu r p) := by
              rw [← hcast_cS, ← hcast_cG]; ring
            linarith)
        rw [(prof.sliceSurfPlus r).map_linear3 cS eps cG
              (fun p => matFrobSq (prof.Su r p))
              (fun p => threeTensorFrobSq (prof.Tu r p))
              (fun p => vecNormSq (prof.gu r p))
              hcSu hcTu hcGu (habc := hcRhsU)] at hmono
        exact hmono
      have hcSv := continuous_matFrobSq_of_coord (prof.hSvCont r)
      have hcTv := continuous_threeTensorFrobSq_of_coord (prof.hTvCont r)
      have hcGv := continuous_vecNormSq_of_coord (prof.hGvCont r)
      have hcRhsV :
          Continuous (fun p =>
            (cS * matFrobSq (prof.Sv r p) + eps * threeTensorFrobSq (prof.Tv r p)) +
              cG * vecNormSq (prof.gv r p)) :=
        ((continuous_const.mul hcSv).add (continuous_const.mul hcTv)).add (continuous_const.mul hcGv)
      have hintV :
          (prof.sliceSurfMinus r).eval
              (fun p => 2 * Real.sqrt (vecNormSq (matContractThreeTensor (prof.Sv r p) (prof.Tv r p))))
              (continuous_matContractNorm_of_coord (prof.hSvCont r) (prof.hTvCont r)) ≤
            cS * (prof.sliceSurfMinus r).eval (fun p => matFrobSq (prof.Sv r p)) hcSv +
              eps * (prof.sliceSurfMinus r).eval (fun p => threeTensorFrobSq (prof.Tv r p)) hcTv +
              cG * (prof.sliceSurfMinus r).eval (fun p => vecNormSq (prof.gv r p)) hcGv := by
        have hmono := (prof.sliceSurfMinus r).mono
          (continuous_matContractNorm_of_coord (prof.hSvCont r) (prof.hTvCont r)) hcRhsV
          (fun p => by
            have hkv := sphereHarmonicThreeJet_weighted_kato_young hd
              (prof.Sv r p) (prof.hSv r hr p) (prof.Tv r p) (prof.gv r p) (prof.hTv r hr p)
              heps htheta
            have hid :
                ((((m + 1 : ℕ) : ℝ) + 2 * theta) / (((m + 1 : ℕ) : ℝ) + 2)) / eps *
                    matFrobSq (prof.Sv r p) +
                  eps * (threeTensorFrobSq (prof.Tv r p) +
                    (1 / theta - 1) *
                      (2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) /
                        (((m + 1 : ℕ) : ℝ) + 2)) *
                      vecNormSq (prof.gv r p)) =
                (cS * matFrobSq (prof.Sv r p) + eps * threeTensorFrobSq (prof.Tv r p)) +
                  cG * vecNormSq (prof.gv r p) := by
              rw [← hcast_cS, ← hcast_cG]; ring
            linarith)
        rw [(prof.sliceSurfMinus r).map_linear3 cS eps cG
              (fun p => matFrobSq (prof.Sv r p))
              (fun p => threeTensorFrobSq (prof.Tv r p))
              (fun p => vecNormSq (prof.gv r p))
              hcSv hcTv hcGv (habc := hcRhsV)] at hmono
        exact hmono
      have hsc := prof.hSliceGradContraction r hr
      dsimp [Kint']
      linarith
  have hC_nn : 0 ≤ telescopingTubeTraceConst m curvMax :=
    le_of_lt (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam hSimons).1
  have hcS_nn : 0 ≤ cS := by dsimp [cS]; positivity
  have h1theta_nn : 0 ≤ 1 / theta - 1 := by
    have h1 : 1 ≤ 1 / theta := (one_le_div htheta).mpr htheta_le
    linarith
  have hcG_nn : 0 ≤ cG := by
    dsimp [cG]
    exact mul_nonneg (mul_nonneg (le_of_lt heps) h1theta_nn) (by positivity)
  have hm_slice := mul_le_mul_of_nonneg_left prof.hSliceIntLe hC_nn
  have hm_IS := mul_le_mul_of_nonneg_left prof.hISLe hcS_nn
  have hm_IT := mul_le_mul_of_nonneg_left prof.hITLe (le_of_lt heps)
  have hm_IG := mul_le_mul_of_nonneg_left prof.hIGLe hcG_nn
  dsimp [Kint] at hgrad_int_le
  linarith [prof.hSliceInit, htrace, hgrad_int_le, hm_slice, hm_IS, hm_IT, hm_IG]

/-- Conditional PDE and integral model of a closed (compact) embedded minimal hypersurface
`Σ^m ⊂ S^{m+1}` dividing `S^{m+1}` into two domains `Ω₁, Ω₂` with `∂Ω₁ = ∂Ω₂ = Σ`, first
eigenfunction `f : Σ → ℝ` (`Δ_Σ f + λ₁ f = 0`), and harmonic extensions `u` on `Ω₁`, `v` on `Ω₂`
(`u|_Σ = v|_Σ = f`), packaging the continuous boundary trace fields on compact `Sigma`, the
continuous-function surface integral `surf`, the raw focal-tube parallel-slice profile `tubeSlice`,
and the standard Reilly, Green-flux, Poincaré, and third-order Bochner-Reilly identities. -/
structure TwoDomainThirdOrderMinimalModel (m : ℕ) (Sigma : Type*)
    [TopologicalSpace Sigma] [CompactSpace Sigma] where
  surf : SurfaceIntegralFunctional Sigma
  lamOne : ℝ
  curvMin : ℝ
  curvMax : ℝ
  dirichletEnergy : ℝ
  hessEnergy : ℝ
  thirdJetEnergy : ℝ
  mu : Sigma → Fin m → ℝ
  eigenfun : Sigma → ℝ
  normalJump : Sigma → ℝ
  Hu : Sigma → Fin m → Fin m → ℝ
  Hv : Sigma → Fin m → Fin m → ℝ
  du : Sigma → Fin m → ℝ
  dv : Sigma → Fin m → ℝ
  hMuCont : ∀ i : Fin m, Continuous (fun p => mu p i)
  hEigenfunCont : Continuous eigenfun
  hNormalJumpCont : Continuous normalJump
  hHuCont : ∀ i j : Fin m, Continuous (fun p => Hu p i j)
  hHvCont : ∀ i j : Fin m, Continuous (fun p => Hv p i j)
  hDuCont : ∀ i : Fin m, Continuous (fun p => du p i)
  hDvCont : ∀ i : Fin m, Continuous (fun p => dv p i)
  hDim : 2 ≤ m
  hChoiWang : (m : ℝ) / 2 ≤ lamOne
  hTakahashi : lamOne ≤ (m : ℝ)
  hCurvMinNonneg : 0 ≤ curvMin
  hCurvMinLeMax : curvMin ≤ curvMax
  hSimons : (m : ℝ) ≤ curvMax ^ 2
  hDirichletPos : 0 < dirichletEnergy
  hMinimal : ∀ p : Sigma, ∑ i : Fin m, mu p i = 0
  hCurvRange : ∀ p : Sigma,
    curvMin ^ 2 ≤ vecNormSq (mu p) ∧ vecNormSq (mu p) ≤ curvMax ^ 2
  hTangentialDiff : ∀ (p : Sigma) (i j : Fin m),
    Hu p i j - Hv p i j = if i = j then mu p i * normalJump p else 0
  hTangentialTrace : ∀ p : Sigma,
    ∑ i : Fin m, (Hu p i i + Hv p i i) = -2 * lamOne * eigenfun p
  /-- Reilly inequality summed over `Ω₁` and `Ω₂` (`H_Σ = 0`). -/
  hReilly : hessEnergy ≤ (2 * lamOne - (m : ℝ)) * dirichletEnergy
  /-- Two-domain Green flux identity `∫_{Ω₁} |∇u|² + ∫_{Ω₂} |∇v|² = ∫_Σ f (⟨∇v, n⟩ - ⟨∇u, n⟩)`. -/
  hGreenFlux : dirichletEnergy =
    surf.eval (fun p => eigenfun p * normalJump p) (hEigenfunCont.mul hNormalJumpCont)
  /-- First-eigenvalue Poincaré inequality on mean-zero normal derivative jump. -/
  hNormalJumpPoincare :
    lamOne * surf.eval (fun p => (normalJump p) ^ 2) (hNormalJumpCont.pow 2) ≤
      surf.eval (fun p => ∑ i : Fin m, (du p i - dv p i) ^ 2)
        (continuous_finset_sum Finset.univ (fun i _ => ((hDuCont i).sub (hDvCont i)).pow 2))
  /-- Spatially slice-integrated focal-tube parallel-slice coarea and ambient `(m + 1)`-dimensional
  harmonic 2-jet/3-jet profile on `Sigma` from which the combined focal-tube + three-jet boundary
  trace bound is derived. -/
  tubeSlice : FocalTubeTwoDomainThreeJetSliceProfile m Sigma curvMax
    (surf.eval
      (fun p =>
        (∑ i : Fin m, ∑ j : Fin m, ((Hu p i j) ^ 2 + (Hv p i j) ^ 2)) +
          2 * (∑ i : Fin m, ((du p i) ^ 2 + (dv p i) ^ 2)) +
          2 * (lamOne * eigenfun p) ^ 2)
      (((continuous_finset_sum Finset.univ (fun i _ =>
          continuous_finset_sum Finset.univ (fun j _ =>
            ((hHuCont i j).pow 2).add ((hHvCont i j).pow 2)))).add
        (continuous_const.mul (continuous_finset_sum Finset.univ (fun i _ =>
          ((hDuCont i).pow 2).add ((hDvCont i).pow 2))))).add
        (continuous_const.mul ((continuous_const.mul hEigenfunCont).pow 2))))
    hessEnergy thirdJetEnergy dirichletEnergy
  /-- Two-domain third-order Bochner-Reilly identity (`arXiv:2603.20890v1`, Theorem 1.3 & Lemma 4.2). -/
  hThirdOrderBochnerIdentity :
    thirdJetEnergy =
      2 * (2 * lamOne ^ 2 - 2 * (m : ℝ) * lamOne + (m : ℝ) ^ 2 + (m : ℝ)) * dirichletEnergy +
      5 * surf.eval (fun p => ∑ i : Fin m, mu p i * ((dv p i) ^ 2 - (du p i) ^ 2))
            (continuous_finset_sum Finset.univ (fun i _ =>
              (hMuCont i).mul (((hDvCont i).pow 2).sub ((hDuCont i).pow 2)))) +
      surf.eval (fun p => ∑ i : Fin m, ∑ j : Fin m, mu p i * ((Hv p i j) ^ 2 - (Hu p i j) ^ 2))
            (continuous_finset_sum Finset.univ (fun i _ =>
              continuous_finset_sum Finset.univ (fun j _ =>
                (hMuCont i).mul (((hHvCont i j).pow 2).sub ((hHuCont i j).pow 2))))) +
      2 * lamOne * surf.eval
            (fun p => eigenfun p * (∑ i : Fin m, mu p i * (Hu p i i - Hv p i i)))
            (hEigenfunCont.mul (continuous_finset_sum Finset.univ (fun i _ =>
              (hMuCont i).mul ((hHuCont i i).sub (hHvCont i i)))))

namespace TwoDomainThirdOrderMinimalModel

lemma cont_muNormSq {m : ℕ} {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma) :
    Continuous (fun p => vecNormSq (mdl.mu p)) :=
  continuous_vecNormSq_of_coord mdl.hMuCont

lemma cont_upgradedBoundaryIntegrand {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma) (eps : ℝ) :
    Continuous (fun p =>
      (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
        (mdl.lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
          ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
            vecNormSq (mdl.mu p)) * (mdl.normalJump p) ^ 2 -
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
          |mdl.eigenfun p * mdl.normalJump p|) := by
  have hmu := mdl.cont_muNormSq
  have hf2 := mdl.hEigenfunCont.pow 2
  have hnu2 := mdl.hNormalJumpCont.pow 2
  have habs := (mdl.hEigenfunCont.mul mdl.hNormalJumpCont).abs
  exact ((continuous_const.mul hf2).add
    ((continuous_const.add ((continuous_const.sub (continuous_const.mul hmu)).mul hmu)).mul hnu2)).sub
    ((continuous_const.mul hmu).mul habs)

/-- Derives the combined focal-tube + three-jet boundary trace inequality for `mdl` from its raw
slice profile `mdl.tubeSlice`. -/
theorem focalTubeThreeJetTrace {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 < theta) (htheta_le : theta ≤ 1) :
    mdl.surf.eval
      (fun p =>
        (∑ i : Fin m, ∑ j : Fin m, ((mdl.Hu p i j) ^ 2 + (mdl.Hv p i j) ^ 2)) +
          2 * (∑ i : Fin m, ((mdl.du p i) ^ 2 + (mdl.dv p i) ^ 2)) +
          2 * (mdl.lamOne * mdl.eigenfun p) ^ 2)
      (((continuous_finset_sum Finset.univ (fun i _ =>
          continuous_finset_sum Finset.univ (fun j _ =>
            ((mdl.hHuCont i j).pow 2).add ((mdl.hHvCont i j).pow 2)))).add
        (continuous_const.mul (continuous_finset_sum Finset.univ (fun i _ =>
          ((mdl.hDuCont i).pow 2).add ((mdl.hDvCont i).pow 2))))).add
        (continuous_const.mul ((continuous_const.mul mdl.hEigenfunCont).pow 2))) ≤
      (telescopingTubeTraceConst m mdl.curvMax +
        (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) * mdl.hessEnergy +
      eps * mdl.thirdJetEnergy +
      eps * (1 / theta - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) *
        mdl.dirichletEnergy :=
  focalTube_threeJet_combined_trace_bound mdl.hDim
    (le_trans mdl.hCurvMinNonneg mdl.hCurvMinLeMax) mdl.hSimons
    mdl.tubeSlice heps htheta htheta_le

end TwoDomainThirdOrderMinimalModel

/-- **Upgraded Two-Domain Third-Order Boundary Integral Inequality**
(conditional on `TwoDomainThirdOrderMinimalModel`, upgrading Zhao `arXiv:2603.20890v1`, Lemma 4.6
simultaneously with `C_{tele}(m, Λ)`, adaptive three-jet Kato-Young `(m + 1 + 2 θ) / (m + 3)`, and
`q_{var}(m) = (m - 2)² / (m (m - 1))`):
For every `ε > 0` with `(25 / 4) ((m - 1) / m) Λ² ε² ≤ 1` and every `0 < θ ≤ 1`,
`[(2 λ₁ - m) (C_{tele}(m, Λ) + ((m + 1 + 2 θ) / (m + 3)) / ε)
   + 2 ε (2 λ₁² - 2 m λ₁ + m² + m + (1 / θ - 1) m (m + 1) / (m + 3))] * E_{dir}`
dominates the upgraded continuous boundary quadratic integral over `Σ`. -/
theorem thirdOrder_upgraded_bochner_lemma {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 < theta) (htheta_le : theta ≤ 1)
    (hgrad_nn : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2 ≤ 1) :
    mdl.surf.eval (fun p =>
      (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
        (mdl.lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
          ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
            vecNormSq (mdl.mu p)) * (mdl.normalJump p) ^ 2 -
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
          |mdl.eigenfun p * mdl.normalJump p|)
      (mdl.cont_upgradedBoundaryIntegrand eps) ≤
    ((2 * mdl.lamOne - (m : ℝ)) *
        (telescopingTubeTraceConst m mdl.curvMax +
          (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) +
      2 * eps *
        (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
          (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))) *
      mdl.dirichletEnergy := by
  have hm : 2 ≤ m := mdl.hDim
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlam_nn : 0 ≤ mdl.lamOne := by linarith [mdl.hChoiWang]
  have hmu : Continuous (fun p => vecNormSq (mdl.mu p)) := mdl.cont_muNormSq
  have hf2 : Continuous (fun p => (mdl.eigenfun p) ^ 2) := mdl.hEigenfunCont.pow 2
  have hnu2 : Continuous (fun p => (mdl.normalJump p) ^ 2) := mdl.hNormalJumpCont.pow 2
  have habs : Continuous (fun p => |mdl.eigenfun p * mdl.normalJump p|) :=
    (mdl.hEigenfunCont.mul mdl.hNormalJumpCont).abs
  have hc_base : Continuous (fun p =>
      (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
        ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
          vecNormSq (mdl.mu p) * (mdl.normalJump p) ^ 2 -
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
          |mdl.eigenfun p * mdl.normalJump p|) :=
    ((continuous_const.mul hf2).add
      (((continuous_const.sub (continuous_const.mul hmu)).mul hmu).mul hnu2)).sub
      ((continuous_const.mul hmu).mul habs)
  have hc_grad_diff : Continuous (fun p => ∑ i : Fin m, (mdl.du p i - mdl.dv p i) ^ 2) :=
    continuous_finsetSum Finset.univ (fun i _ => ((mdl.hDuCont i).sub (mdl.hDvCont i)).pow 2)
  have hc_bdy : Continuous (fun p =>
      (∑ i : Fin m, ∑ j : Fin m, ((mdl.Hu p i j) ^ 2 + (mdl.Hv p i j) ^ 2)) +
        2 * (∑ i : Fin m, ((mdl.du p i) ^ 2 + (mdl.dv p i) ^ 2)) +
        2 * (mdl.lamOne * mdl.eigenfun p) ^ 2) :=
    ((continuous_finsetSum Finset.univ (fun i _ =>
        continuous_finsetSum Finset.univ (fun j _ =>
          ((mdl.hHuCont i j).pow 2).add ((mdl.hHvCont i j).pow 2)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ (fun i _ =>
        ((mdl.hDuCont i).pow 2).add ((mdl.hDvCont i).pow 2))))).add
      (continuous_const.mul ((continuous_const.mul mdl.hEigenfunCont).pow 2))
  have hc_j1 : Continuous (fun p => ∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      (mdl.hMuCont i).mul (((mdl.hDvCont i).pow 2).sub ((mdl.hDuCont i).pow 2)))
  have hc_j2 : Continuous (fun p =>
      ∑ i : Fin m, ∑ j : Fin m, mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2)) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      continuous_finsetSum Finset.univ (fun j _ =>
        (mdl.hMuCont i).mul (((mdl.hHvCont i j).pow 2).sub ((mdl.hHuCont i j).pow 2))))
  have hc_j3 : Continuous (fun p =>
      mdl.eigenfun p * (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i))) :=
    mdl.hEigenfunCont.mul (continuous_finsetSum Finset.univ (fun i _ =>
      (mdl.hMuCont i).mul ((mdl.hHuCont i i).sub (mdl.hHvCont i i))))
  have hc_jump : Continuous (fun p =>
      5 * eps * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
        eps * (∑ i : Fin m, ∑ j : Fin m,
          mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2)) +
        2 * eps * mdl.lamOne * mdl.eigenfun p *
          (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i))) :=
    ((continuous_const.mul hc_j1).add (continuous_const.mul hc_j2)).add
      ((continuous_const.mul mdl.hEigenfunCont).mul
        (continuous_finsetSum Finset.univ (fun i _ =>
          (mdl.hMuCont i).mul ((mdl.hHuCont i i).sub (mdl.hHvCont i i)))))
  set cgrad := 1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2
  -- Step 1: Integrate pointwise_boundary_hessian_parallelogram_bound over Sigma.
  have hpt :
      ∀ p : Sigma,
        ((2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
          ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
            vecNormSq (mdl.mu p) * (mdl.normalJump p) ^ 2 -
          2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
            |mdl.eigenfun p * mdl.normalJump p|) +
          cgrad * (∑ i : Fin m, (mdl.du p i - mdl.dv p i) ^ 2) ≤
        ((∑ i : Fin m, ∑ j : Fin m, ((mdl.Hu p i j) ^ 2 + (mdl.Hv p i j) ^ 2)) +
            2 * (∑ i : Fin m, ((mdl.du p i) ^ 2 + (mdl.dv p i) ^ 2)) +
            2 * (mdl.lamOne * mdl.eigenfun p) ^ 2) -
          (5 * eps * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
            eps * (∑ i : Fin m, ∑ j : Fin m,
              mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2)) +
            2 * eps * mdl.lamOne * mdl.eigenfun p *
              (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i))) := by
    intro p
    have hpar := pointwise_boundary_hessian_parallelogram_bound hm (mdl.mu p) (mdl.hMinimal p)
      (mdl.Hu p) (mdl.Hv p) (mdl.du p) (mdl.dv p) (le_of_lt heps) hlam_nn
      (mdl.hCurvRange p).2 (mdl.hTangentialDiff p) (mdl.hTangentialTrace p)
    dsimp [cgrad]
    linarith
  have hc_cgrad_diff : Continuous (fun p => cgrad * (∑ i : Fin m, (mdl.du p i - mdl.dv p i) ^ 2)) :=
    continuous_const.mul hc_grad_diff
  have hc_lhs_pt : Continuous (fun p =>
      ((2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
        ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
          vecNormSq (mdl.mu p) * (mdl.normalJump p) ^ 2 -
        2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
          |mdl.eigenfun p * mdl.normalJump p|) +
        cgrad * (∑ i : Fin m, (mdl.du p i - mdl.dv p i) ^ 2)) :=
    hc_base.add hc_cgrad_diff
  have hc_rhs_pt : Continuous (fun p =>
      ((∑ i : Fin m, ∑ j : Fin m, ((mdl.Hu p i j) ^ 2 + (mdl.Hv p i j) ^ 2)) +
          2 * (∑ i : Fin m, ((mdl.du p i) ^ 2 + (mdl.dv p i) ^ 2)) +
          2 * (mdl.lamOne * mdl.eigenfun p) ^ 2) -
        (5 * eps * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
          eps * (∑ i : Fin m, ∑ j : Fin m,
            mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2)) +
          2 * eps * mdl.lamOne * mdl.eigenfun p *
            (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i)))) :=
    hc_bdy.sub hc_jump
  have hint := mdl.surf.mono hc_lhs_pt hc_rhs_pt hpt
  rw [mdl.surf.map_add _ _ hc_base hc_cgrad_diff,
    mdl.surf.map_const_mul cgrad _ hc_grad_diff,
    mdl.surf.map_sub _ _ hc_bdy hc_jump] at hint
  -- Express the subtracted boundary jump integral via mdl.hThirdOrderBochnerIdentity!
  have hjump_int :
      mdl.surf.eval (fun p =>
        5 * eps * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
          eps * (∑ i : Fin m, ∑ j : Fin m,
            mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2)) +
          2 * eps * mdl.lamOne * mdl.eigenfun p *
            (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i))) hc_jump =
        eps * mdl.thirdJetEnergy -
          2 * eps * (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ)) *
            mdl.dirichletEnergy := by
    have hc_j1s : Continuous (fun p =>
        (5 * eps) * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2))) :=
      continuous_const.mul hc_j1
    have hc_j2s : Continuous (fun p =>
        eps * (∑ i : Fin m, ∑ j : Fin m,
          mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2))) :=
      continuous_const.mul hc_j2
    have hc_j3s : Continuous (fun p =>
        (2 * eps * mdl.lamOne) *
          (mdl.eigenfun p * (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i)))) :=
      continuous_const.mul hc_j3
    have hc_j12s : Continuous (fun p =>
        (5 * eps) * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
          eps * (∑ i : Fin m, ∑ j : Fin m,
            mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2))) :=
      hc_j1s.add hc_j2s
    have hc_jump2 : Continuous (fun p =>
        ((5 * eps) * (∑ i : Fin m, mdl.mu p i * ((mdl.dv p i) ^ 2 - (mdl.du p i) ^ 2)) +
          eps * (∑ i : Fin m, ∑ j : Fin m,
            mdl.mu p i * ((mdl.Hv p i j) ^ 2 - (mdl.Hu p i j) ^ 2))) +
          (2 * eps * mdl.lamOne) *
            (mdl.eigenfun p * (∑ i : Fin m, mdl.mu p i * (mdl.Hu p i i - mdl.Hv p i i)))) :=
      hc_j12s.add hc_j3s
    have hcongr := mdl.surf.eval_congr hc_jump hc_jump2 (fun _ => by ring)
    rw [hcongr,
      mdl.surf.map_add _ _ hc_j12s hc_j3s,
      mdl.surf.map_add _ _ hc_j1s hc_j2s,
      mdl.surf.map_const_mul (5 * eps) _ hc_j1,
      mdl.surf.map_const_mul eps _ hc_j2,
      mdl.surf.map_const_mul (2 * eps * mdl.lamOne) _ hc_j3,
      mdl.hThirdOrderBochnerIdentity]
    ring
  rw [hjump_int] at hint
  -- Apply Poincaré inequality on the gradient-jump integral:
  have hcgrad_nn : 0 ≤ cgrad := sub_nonneg.mpr hgrad_nn
  have hpoinc := mul_le_mul_of_nonneg_left mdl.hNormalJumpPoincare hcgrad_nn
  -- Combine LHS into a single surf.eval:
  have hlhs_merge :
      mdl.surf.eval (fun p =>
        (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
          (mdl.lamOne * cgrad +
            ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
              vecNormSq (mdl.mu p)) * (mdl.normalJump p) ^ 2 -
          2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
            |mdl.eigenfun p * mdl.normalJump p|)
        (mdl.cont_upgradedBoundaryIntegrand eps) =
      mdl.surf.eval (fun p =>
        (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
          ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
            vecNormSq (mdl.mu p) * (mdl.normalJump p) ^ 2 -
          2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
            |mdl.eigenfun p * mdl.normalJump p|) hc_base +
        cgrad * (mdl.lamOne * mdl.surf.eval (fun p => (mdl.normalJump p) ^ 2) hnu2) := by
    have hc_nu2s : Continuous (fun p => (cgrad * mdl.lamOne) * (mdl.normalJump p) ^ 2) :=
      continuous_const.mul hnu2
    have hc_merge2 : Continuous (fun p =>
        ((2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
          ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
            vecNormSq (mdl.mu p) * (mdl.normalJump p) ^ 2 -
          2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
            |mdl.eigenfun p * mdl.normalJump p|) +
          (cgrad * mdl.lamOne) * (mdl.normalJump p) ^ 2) :=
      hc_base.add hc_nu2s
    have hcongr := mdl.surf.eval_congr (mdl.cont_upgradedBoundaryIntegrand eps) hc_merge2
      (fun _ => by ring)
    rw [hcongr,
      mdl.surf.map_add _ _ hc_base hc_nu2s,
      mdl.surf.map_const_mul (cgrad * mdl.lamOne) _ hnu2]
    ring
  -- Apply derived focalTubeThreeJetTrace + hReilly on the RHS!
  have htrace := mdl.focalTubeThreeJetTrace heps htheta htheta_le
  have hC_nn : 0 ≤ telescopingTubeTraceConst m mdl.curvMax := by
    have hLam_nn : 0 ≤ mdl.curvMax := le_trans mdl.hCurvMinNonneg mdl.hCurvMinLeMax
    exact le_of_lt (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam_nn mdl.hSimons).1
  have hcoeff_hess_nn :
      0 ≤ telescopingTubeTraceConst m mdl.curvMax +
          (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps :=
    add_nonneg hC_nn (by positivity)
  have hreilly_mul := mul_le_mul_of_nonneg_left mdl.hReilly hcoeff_hess_nn
  have hrhs_alg :
      (telescopingTubeTraceConst m mdl.curvMax +
          (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) *
        ((2 * mdl.lamOne - (m : ℝ)) * mdl.dirichletEnergy) +
      eps * mdl.thirdJetEnergy +
      eps * (1 / theta - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) * mdl.dirichletEnergy -
      (eps * mdl.thirdJetEnergy -
        2 * eps * (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ)) *
          mdl.dirichletEnergy) =
      ((2 * mdl.lamOne - (m : ℝ)) *
          (telescopingTubeTraceConst m mdl.curvMax +
            (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) +
        2 * eps *
          (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
            (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))) *
        mdl.dirichletEnergy := by
    ring
  rw [hlhs_merge]
  linarith [hint, hpoinc, htrace, hreilly_mul, hrhs_alg]

/-- **Master Two-Parameter Third-Order Concave-Endpoint Eigenvalue Inequality**
(conditional on `TwoDomainThirdOrderMinimalModel`):
For any `ε > 0` and `0 < θ ≤ 1` such that `(25 / 4) ((m - 1) / m) Λ² ε² ≤ 1` and
`q_{var}(m) ε² Λ² ≤ 1`, canceling `E_{dir} > 0` via AM-GM and `concave_sqrt_quad_endpoint_min`
yields:
`2 √((m + 1) / m) λ₁ * min (η_{new}(|A|_{min}²)) (η_{new}(Λ²))
  ≤ (2 λ₁ - m) (C_{tele}(m, Λ) + ((m + 1 + 2 θ) / (m + 3)) / ε)
    + 2 ε (2 λ₁² - 2 m λ₁ + m² + m + (1 / θ - 1) m (m + 1) / (m + 3))`,
provided `0 ≤ min (η_{new}(|A|_{min}²)) (η_{new}(Λ²))`. -/
theorem thirdOrder_master_eigenvalue_bound {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 < theta) (htheta_le : theta ≤ 1)
    (hgrad_nn : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2 ≤ 1)
    (hquart_nn : quarticCurvVarianceFactor m * eps ^ 2 * mdl.curvMax ^ 2 ≤ 1)
    (heta_min_nn :
      0 ≤ min (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMin ^ 2))
              (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMax ^ 2))) :
    2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
        min (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMin ^ 2))
            (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMax ^ 2)) ≤
      (2 * mdl.lamOne - (m : ℝ)) *
        (telescopingTubeTraceConst m mdl.curvMax +
          (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps) +
      2 * eps *
        (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
          (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))) := by
  have hm : 2 ≤ m := mdl.hDim
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlam_pos : 0 < mdl.lamOne := by linarith [mdl.hChoiWang]
  have hboch := thirdOrder_upgraded_bochner_lemma mdl heps htheta htheta_le hgrad_nn
  set M_eta := min (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMin ^ 2))
                   (thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps (mdl.curvMax ^ 2))
  set cgrad := 1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2
  have hcgrad_nn : 0 ≤ cgrad := sub_nonneg.mpr hgrad_nn
  have hq_nn : 0 ≤ quarticCurvVarianceFactor m := (quarticCurvVarianceFactor_bounds hm).1
  -- Pointwise AM-GM + zero-calculus endpoint concavity on y = vecNormSq (mdl.mu p) ∈ [curvMin², curvMax²]:
  have hpt_amgm :
      ∀ p : Sigma,
        (2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * M_eta) *
            |mdl.eigenfun p * mdl.normalJump p| ≤
          (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
            (mdl.lamOne * cgrad +
              ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
                vecNormSq (mdl.mu p)) * (mdl.normalJump p) ^ 2 -
            2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
              |mdl.eigenfun p * mdl.normalJump p| := by
    intro p
    set y := vecNormSq (mdl.mu p)
    have hy_range := mdl.hCurvRange p
    have hy_nn : 0 ≤ y := le_trans (sq_nonneg _) hy_range.1
    have hqy_le : quarticCurvVarianceFactor m * eps ^ 2 * y ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hy_range.2 (mul_nonneg hq_nn (sq_nonneg eps))) hquart_nn
    have hrad_y_nn : 0 ≤ 2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y) :=
      add_nonneg (mul_nonneg (by linarith) hcgrad_nn) (mul_nonneg hy_nn (sub_nonneg.mpr hqy_le))
    set a := Real.sqrt (2 * (((m : ℝ) + 1) / (m : ℝ))) * mdl.lamOne * |mdl.eigenfun p|
    set b := Real.sqrt (mdl.lamOne * cgrad +
      ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * y) * y) * |mdl.normalJump p|
    have ha_sq : a ^ 2 = (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 := by
      dsimp [a]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hb_rad_eq :
        mdl.lamOne * cgrad + ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * y) * y =
          (2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) / 2 := by
      ring
    have hb_sq :
        b ^ 2 =
          (mdl.lamOne * cgrad +
            ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * y) * y) *
            (mdl.normalJump p) ^ 2 := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt (by rw [hb_rad_eq]; positivity), sq_abs]
    have hab :
        2 * a * b =
          2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
            Real.sqrt (2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) *
            |mdl.eigenfun p * mdl.normalJump p| := by
      dsimp [a, b]
      rw [hb_rad_eq, abs_mul]
      have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs_mul :
          Real.sqrt (2 * (((m : ℝ) + 1) / (m : ℝ))) *
              Real.sqrt ((2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) / 2) =
            Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) *
              Real.sqrt (2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hrad_y_nn]
        field_simp [ne_of_gt hs2_pos]
      calc
        2 * (Real.sqrt (2 * (((m : ℝ) + 1) / (m : ℝ))) * mdl.lamOne * |mdl.eigenfun p|) *
            (Real.sqrt ((2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) / 2) *
              |mdl.normalJump p|)
          = 2 * (Real.sqrt (2 * (((m : ℝ) + 1) / (m : ℝ))) *
              Real.sqrt ((2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) / 2)) *
              mdl.lamOne * (|mdl.eigenfun p| * |mdl.normalJump p|) := by ring
        _ = 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
              Real.sqrt (2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) *
              (|mdl.eigenfun p| * |mdl.normalJump p|) := by rw [hs_mul]; ring
    have hamgm : 2 * a * b ≤ a ^ 2 + b ^ 2 := by linarith [sq_nonneg (a - b)]
    rw [ha_sq, hb_sq, hab] at hamgm
    -- Concave endpoint minimum on [curvMin², curvMax²]:
    have hconc : M_eta ≤ thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps y := by
      have hmin_le : mdl.curvMin ^ 2 ≤ mdl.curvMax ^ 2 :=
        pow_le_pow_left₀ mdl.hCurvMinNonneg mdl.hCurvMinLeMax 2
      have hq0_le : quarticCurvVarianceFactor m * eps ^ 2 * mdl.curvMin ^ 2 ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hq_nn (sq_nonneg eps))) hquart_nn
      have hrad0 :
          0 ≤ 2 * mdl.lamOne * cgrad + 1 * (mdl.curvMin ^ 2) -
            (quarticCurvVarianceFactor m * eps ^ 2) * (mdl.curvMin ^ 2) ^ 2 := by
        have heq0 :
            2 * mdl.lamOne * cgrad + 1 * (mdl.curvMin ^ 2) -
                (quarticCurvVarianceFactor m * eps ^ 2) * (mdl.curvMin ^ 2) ^ 2 =
              2 * mdl.lamOne * cgrad +
                mdl.curvMin ^ 2 * (1 - quarticCurvVarianceFactor m * eps ^ 2 * mdl.curvMin ^ 2) := by
          ring
        rw [heq0]
        exact add_nonneg (mul_nonneg (by linarith) hcgrad_nn)
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq0_le))
      have hrad1 :
          0 ≤ 2 * mdl.lamOne * cgrad + 1 * (mdl.curvMax ^ 2) -
            (quarticCurvVarianceFactor m * eps ^ 2) * (mdl.curvMax ^ 2) ^ 2 := by
        have heq1 :
            2 * mdl.lamOne * cgrad + 1 * (mdl.curvMax ^ 2) -
                (quarticCurvVarianceFactor m * eps ^ 2) * (mdl.curvMax ^ 2) ^ 2 =
              2 * mdl.lamOne * cgrad +
                mdl.curvMax ^ 2 * (1 - quarticCurvVarianceFactor m * eps ^ 2 * mdl.curvMax ^ 2) := by
          ring
        rw [heq1]
        exact add_nonneg (mul_nonneg (by linarith) hcgrad_nn)
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hquart_nn))
      have hc := concave_sqrt_quad_endpoint_min
        (A := 2 * mdl.lamOne * cgrad) (E := 1)
        (B := quarticCurvVarianceFactor m * eps ^ 2)
        (C := Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * eps) (D := 0)
        (yzero := mdl.curvMin ^ 2) (yone := mdl.curvMax ^ 2) (y := y)
        (mul_nonneg hq_nn (sq_nonneg eps)) hy_range hrad0 hrad1
      have hrew_eta :
          ∀ u : ℝ,
            Real.sqrt (2 * mdl.lamOne * cgrad + 1 * u -
                (quarticCurvVarianceFactor m * eps ^ 2) * u ^ 2) -
              Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * eps * u - 0 =
            thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps u := by
        intro u
        unfold thirdOrderEtaProfile
        dsimp [cgrad]
        have hr :
            2 * mdl.lamOne *
                (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
              1 * u - (quarticCurvVarianceFactor m * eps ^ 2) * u ^ 2 =
            2 * mdl.lamOne *
                (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
              u * (1 - quarticCurvVarianceFactor m * eps ^ 2 * u) := by
          ring
        rw [hr, sub_zero]
      rw [hrew_eta (mdl.curvMin ^ 2), hrew_eta (mdl.curvMax ^ 2), hrew_eta y] at hc
      exact hc
    have hsub_id :
        2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
            thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps y =
          2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
              Real.sqrt (2 * mdl.lamOne * cgrad + y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) -
            2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * y := by
      unfold thirdOrderEtaProfile
      dsimp [cgrad]
      have hsq_mp :
          Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) =
            ((m : ℝ) + 1) / (m : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc
        2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
            (Real.sqrt (2 * mdl.lamOne *
                (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
              y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) -
              Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * eps * y)
          = 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
              Real.sqrt (2 * mdl.lamOne *
                (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * mdl.curvMax ^ 2 * eps ^ 2) +
                y * (1 - quarticCurvVarianceFactor m * eps ^ 2 * y)) -
            2 * (Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) *
              eps * mdl.lamOne * y := by ring
        _ = _ := by rw [hsq_mp]; ring
    have hfac_pos : 0 ≤ 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
        |mdl.eigenfun p * mdl.normalJump p| := by positivity
    have hmul_conc :
        (2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * M_eta) *
            |mdl.eigenfun p * mdl.normalJump p| ≤
          (2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
            thirdOrderEtaProfile m mdl.lamOne mdl.curvMax eps y) *
            |mdl.eigenfun p * mdl.normalJump p| := by
      have hm1 := mul_le_mul_of_nonneg_left hconc
        (by positivity : 0 ≤ 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne)
      exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
    rw [hsub_id] at hmul_conc
    linarith
  have hc_abs : Continuous (fun p => |mdl.eigenfun p * mdl.normalJump p|) :=
    (mdl.hEigenfunCont.mul mdl.hNormalJumpCont).abs
  have hc_abs_scaled : Continuous (fun p =>
      (2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * M_eta) *
        |mdl.eigenfun p * mdl.normalJump p|) :=
    continuous_const.mul hc_abs
  have hint_amgm := mdl.surf.mono hc_abs_scaled
    (mdl.cont_upgradedBoundaryIntegrand eps) hpt_amgm
  rw [mdl.surf.map_const_mul _ _ hc_abs] at hint_amgm
  -- Green flux lower bound: dirichletEnergy ≤ surf.eval |eigenfun * normalJump|.
  have hflux_le :
      mdl.dirichletEnergy ≤ mdl.surf.eval (fun p => |mdl.eigenfun p * mdl.normalJump p|) hc_abs := by
    rw [mdl.hGreenFlux]
    exact mdl.surf.mono (mdl.hEigenfunCont.mul mdl.hNormalJumpCont) hc_abs (fun _ => le_abs_self _)
  have hcoeff_eta_nn : 0 ≤ 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * M_eta :=
    mul_nonneg (by positivity) heta_min_nn
  have hdir_mul := mul_le_mul_of_nonneg_left hflux_le hcoeff_eta_nn
  have hall := le_trans hdir_mul (le_trans hint_amgm hboch)
  exact le_of_mul_le_mul_right hall mdl.hDirichletPos

/-! ## Section: Explicit Closed-Form General Eigenvalue Bounds & Strict Improvements Over Zhao & Yu -/

/-- Endpoint curvature profile `η_{min}(m, A_{min}, Λ)` at `ε = 1 / (4 Λ)` and `2 λ₁ ≥ m`:
`√((39 m + 25) / 64 + A_{min}² (1 - (q_{var}(m) / (16 Λ²)) A_{min}²)) - (1 / (4 Λ)) √((m + 1) / m) A_{min}²`. -/
noncomputable def generalMinimalEtaAtMin (m : ℕ) (Amin Lam : ℝ) : ℝ :=
  Real.sqrt
    (((39 * (m : ℝ) + 25) / 64) +
      Amin ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2)) -
    (1 / (4 * Lam)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin ^ 2

/-- Two-domain third-order closed-form lower bound at `ε = 1 / (4 Λ)` with parameter `θ > 0`. -/
noncomputable def sharpenedThirdOrderThetaEigenvalueBound
    (m : ℕ) (theta Amin Lam : ℝ) : ℝ :=
  let etaMin := generalMinimalEtaAtMin m Amin Lam
  let numer :=
    Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * etaMin -
      (1 / (4 * Lam)) *
        ((m : ℝ) ^ 2 + 2 * (m : ℝ) +
          2 * (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))
  let denom :=
    telescopingTubeTraceConst m Lam +
      4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam +
      (m : ℝ) / (4 * Lam) -
      Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin
  (m : ℝ) / 2 + numer / (2 * denom)

/-- General closed-form lower bound (`θ = 1`, `ε = 1 / (4 Λ)`) for closed embedded non-totally-geodesic
minimal hypersurfaces `Σ^m ⊂ S^{m+1}`. -/
noncomputable def sharpenedGeneralMinimalEigenvalueBound (m : ℕ) (Amin Lam : ℝ) : ℝ :=
  sharpenedThirdOrderThetaEigenvalueBound m 1 Amin Lam

/-- Y. Zhao's sharper pre-Cauchy-Schwarz lower bound (`arXiv:2603.20890v1`, Eq. 68). -/
noncomputable def zhaoEqSixtyEightEigenvalueBound (m : ℕ) (Amin Lam : ℝ) : ℝ :=
  (m : ℝ) / 2 +
    (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * Lam)) *
      (Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin -
        ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1))

/-- Y. Zhao's published Main Theorem 1.1 lower bound (`arXiv:2603.20890v1`, Theorem 1.1 / Eq. 69). -/
noncomputable def zhaoMainTheoremEigenvalueBound (m : ℕ) (Amin Lam : ℝ) : ℝ :=
  (m : ℝ) / 2 +
    (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * Lam)) *
      (((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) * Amin +
        (13 / (2 * Real.sqrt 11)) * Real.sqrt (m : ℝ) -
        ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1))

set_option maxHeartbeats 400000 in
/-- Zero-calculus monotonicity of `generalMinimalEtaAtMin` on `[0, Λ]` for all `m ≥ 2`, `Λ ≥ √m`,
enabled by the improved quartic variance factor `q_{var}(m) = (m - 2)² / (m (m - 1))`. -/
theorem generalMinimalEtaAtMin_le_atMax {m : ℕ} (hm : 2 ≤ m)
    {Amin Lam : ℝ} (hAmin : 0 ≤ Amin) (hAmin_le : Amin ≤ Lam) (hsimons : (m : ℝ) ≤ Lam ^ 2) :
    0 < generalMinimalEtaAtMin m Amin Lam ∧
    generalMinimalEtaAtMin m Amin Lam ≤ generalMinimalEtaAtMin m Lam Lam ∧
    Real.sqrt (39 * (m : ℝ) + 25) / 8 ≤ generalMinimalEtaAtMin m Amin Lam ∧
    generalMinimalEtaAtMin m Lam Lam < (11 / 8 : ℝ) * Lam := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hLam_pos : 0 < Lam := by
    rcases le_or_gt 0 Lam with hnn | hneg
    · nlinarith
    · linarith [le_trans hAmin hAmin_le]
  set q := quarticCurvVarianceFactor m
  have hq_nn : 0 ≤ q := (quarticCurvVarianceFactor_bounds hm).1
  have hq_lt_one : q < 1 := (quarticCurvVarianceFactor_bounds hm).2
  set y₀ := Amin ^ 2
  set y₁ := Lam ^ 2
  have hy_le : y₀ ≤ y₁ := pow_le_pow_left₀ hAmin hAmin_le 2
  set A := (39 * (m : ℝ) + 25) / 64
  set B := q / (16 * Lam ^ 2)
  set C := (1 / (4 * Lam)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  have hB_nn : 0 ≤ B := div_nonneg hq_nn (by positivity)
  have hBL2 : B * Lam ^ 2 = q / 16 := by
    dsimp [B]
    have hL2_ne : Lam ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hLam_pos)
    field_simp [hL2_ne]
  have h2BL2_lt_one : 2 * (B * Lam ^ 2) < 1 := by rw [hBL2]; linarith
  set R₀ := A + y₀ * (1 - B * y₀)
  set R₁ := A + y₁ * (1 - B * y₁)
  have hR₁_sub_R₀ : R₁ - R₀ = (y₁ - y₀) * (1 - B * (y₁ + y₀)) := by
    dsimp [R₀, R₁]; ring
  have h1By_pos : 0 < 1 - B * (y₁ + y₀) := by
    have hsum_le : B * (y₁ + y₀) ≤ 2 * (B * Lam ^ 2) := by
      have hy_sum : y₁ + y₀ ≤ 2 * Lam ^ 2 := by dsimp [y₁]; linarith
      calc
        B * (y₁ + y₀) ≤ B * (2 * Lam ^ 2) := mul_le_mul_of_nonneg_left hy_sum hB_nn
        _ = 2 * (B * Lam ^ 2) := by ring
    linarith
  have hR₀_pos : 0 < R₀ := by
    have hBy₀_le : B * y₀ ≤ B * Lam ^ 2 := mul_le_mul_of_nonneg_left hy_le hB_nn
    have h1_pos : 0 < 1 - B * y₀ := by linarith
    dsimp [R₀, A]
    have hA_pos : 0 < (39 * (m : ℝ) + 25) / 64 := by positivity
    have hy₀_nn : 0 ≤ y₀ := sq_nonneg Amin
    positivity
  have hR₁_ge_R₀ : R₀ ≤ R₁ := by
    have hnn : 0 ≤ (y₁ - y₀) * (1 - B * (y₁ + y₀)) :=
      mul_nonneg (sub_nonneg.mpr hy_le) (le_of_lt h1By_pos)
    linarith
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀_pos hR₁_ge_R₀
  -- Key positive-coefficient degree-4 identity: (1 - 2*B*L^2)^2 ≥ 4*C^2*R₁!
  have hkey_sq : 4 * C ^ 2 * R₁ ≤ (1 - 2 * (B * Lam ^ 2)) ^ 2 := by
    have hC2L2 : C ^ 2 * Lam ^ 2 = ((m : ℝ) + 1) / (16 * (m : ℝ)) := by
      dsimp [C]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hL_ne : Lam ≠ 0 := ne_of_gt hLam_pos
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hL_ne, hm_ne]
      ring
    have hR₁_div : R₁ ≤ (A / (m : ℝ) + 1 - q / 16) * Lam ^ 2 := by
      dsimp [R₁, y₁]
      rw [hBL2]
      have hAm : A ≤ (A / (m : ℝ)) * Lam ^ 2 := by
        have hA_nn : 0 ≤ A := by dsimp [A]; positivity
        have h1 : A = (A / (m : ℝ)) * (m : ℝ) := by field_simp [ne_of_gt hm_pos]
        calc
          A = (A / (m : ℝ)) * (m : ℝ) := h1
          _ ≤ (A / (m : ℝ)) * Lam ^ 2 :=
            mul_le_mul_of_nonneg_left hsimons (div_nonneg hA_nn (le_of_lt hm_pos))
      linarith
    have h4C2R₁ :
        4 * C ^ 2 * R₁ ≤ 4 * (((m : ℝ) + 1) / (16 * (m : ℝ))) * (A / (m : ℝ) + 1 - q / 16) := by
      calc
        4 * C ^ 2 * R₁ ≤ 4 * C ^ 2 * ((A / (m : ℝ) + 1 - q / 16) * Lam ^ 2) :=
          mul_le_mul_of_nonneg_left hR₁_div (by positivity)
        _ = 4 * (C ^ 2 * Lam ^ 2) * (A / (m : ℝ) + 1 - q / 16) := by ring
        _ = 4 * (((m : ℝ) + 1) / (16 * (m : ℝ))) * (A / (m : ℝ) + 1 - q / 16) := by rw [hC2L2]
    rw [hBL2]
    refine le_trans h4C2R₁ ?_
    set m2 := (m : ℝ) - 2
    have hm2_nn : 0 ≤ m2 := by dsimp [m2]; linarith
    have hm_eq : (m : ℝ) = m2 + 2 := by dsimp [m2]; ring
    have hpoly :
        (1 - 2 * (q / 16)) ^ 2 -
            4 * (((m : ℝ) + 1) / (16 * (m : ℝ))) * (A / (m : ℝ) + 1 - q / 16) =
          (97 * m2 ^ 4 + 614 * m2 ^ 3 + 1336 * m2 ^ 2 + 1146 * m2 + 331) /
            (256 * (m2 + 2) ^ 2 * (m2 + 1) ^ 2) := by
      dsimp [A, q, quarticCurvVarianceFactor]
      rw [hm_eq]
      have h1 : m2 + 2 ≠ 0 := by linarith
      have h2 : m2 + 2 - 1 ≠ 0 := by linarith
      have h3 : m2 + 1 ≠ 0 := by linarith
      field_simp [h1, h2, h3]
      ring
    have hpoly_nn :
        0 ≤ (97 * m2 ^ 4 + 614 * m2 ^ 3 + 1336 * m2 ^ 2 + 1146 * m2 + 331) /
          (256 * (m2 + 2) ^ 2 * (m2 + 1) ^ 2) := by
      positivity
    linarith
  have hslope_ge : C * (Real.sqrt R₁ + Real.sqrt R₀) ≤ 1 - B * (y₁ + y₀) := by
    have hsum_sqrt : Real.sqrt R₁ + Real.sqrt R₀ ≤ 2 * Real.sqrt R₁ := by
      have hsle : Real.sqrt R₀ ≤ Real.sqrt R₁ := Real.sqrt_le_sqrt hR₁_ge_R₀
      linarith
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have h2C_le : 2 * C * Real.sqrt R₁ ≤ 1 - 2 * (B * Lam ^ 2) := by
      have hlhs_nn : 0 ≤ 2 * C * Real.sqrt R₁ := by positivity
      have hrhs_nn : 0 ≤ 1 - 2 * (B * Lam ^ 2) := by linarith
      have hsq : (2 * C * Real.sqrt R₁) ^ 2 ≤ (1 - 2 * (B * Lam ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hR₁_pos)]
        have h4 : (2 * C) ^ 2 * R₁ = 4 * C ^ 2 * R₁ := by ring
        rw [h4]
        exact hkey_sq
      calc
        2 * C * Real.sqrt R₁ = Real.sqrt ((2 * C * Real.sqrt R₁) ^ 2) :=
          (Real.sqrt_sq hlhs_nn).symm
        _ ≤ Real.sqrt ((1 - 2 * (B * Lam ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 - 2 * (B * Lam ^ 2) := Real.sqrt_sq hrhs_nn
    have hBy_le : B * (y₁ + y₀) ≤ 2 * (B * Lam ^ 2) := by
      have hy_sum : y₁ + y₀ ≤ 2 * Lam ^ 2 := by dsimp [y₁]; linarith
      calc
        B * (y₁ + y₀) ≤ B * (2 * Lam ^ 2) := mul_le_mul_of_nonneg_left hy_sum hB_nn
        _ = 2 * (B * Lam ^ 2) := by ring
    have h1 : C * (Real.sqrt R₁ + Real.sqrt R₀) ≤ 2 * C * Real.sqrt R₁ := by nlinarith
    linarith
  have hmono_diff : 0 ≤ (Real.sqrt R₁ - C * y₁) - (Real.sqrt R₀ - C * y₀) := by
    have hsum_pos : 0 < Real.sqrt R₁ + Real.sqrt R₀ :=
      add_pos (Real.sqrt_pos.mpr hR₁_pos) (Real.sqrt_pos.mpr hR₀_pos)
    have hrat :
        (Real.sqrt R₁ - Real.sqrt R₀) * (Real.sqrt R₁ + Real.sqrt R₀) =
          (y₁ - y₀) * (1 - B * (y₁ + y₀)) := by
      have hdiff_sq :
          (Real.sqrt R₁ - Real.sqrt R₀) * (Real.sqrt R₁ + Real.sqrt R₀) = R₁ - R₀ := by
        calc
          (Real.sqrt R₁ - Real.sqrt R₀) * (Real.sqrt R₁ + Real.sqrt R₀)
            = (Real.sqrt R₁) ^ 2 - (Real.sqrt R₀) ^ 2 := by ring
          _ = R₁ - R₀ := by
              rw [Real.sq_sqrt (le_of_lt hR₁_pos), Real.sq_sqrt (le_of_lt hR₀_pos)]
      rw [hdiff_sq, hR₁_sub_R₀]
    have hmul_c := mul_le_mul_of_nonneg_left hslope_ge (sub_nonneg.mpr hy_le)
    have hrew_c :
        (y₁ - y₀) * (C * (Real.sqrt R₁ + Real.sqrt R₀)) =
          (C * (y₁ - y₀)) * (Real.sqrt R₁ + Real.sqrt R₀) := by
      ring
    rw [hrew_c, ← hrat] at hmul_c
    have hle_sqrt := le_of_mul_le_mul_right hmul_c hsum_pos
    linarith
  have heta_ge_A : Real.sqrt (39 * (m : ℝ) + 25) / 8 ≤ Real.sqrt R₀ - C * y₀ := by
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hR₀_sub_A : R₀ - A = y₀ * (1 - B * y₀) := by dsimp [R₀]; ring
    have hRA_le : Real.sqrt R₀ + Real.sqrt A ≤ 2 * Real.sqrt R₁ := by
      have hs0 : Real.sqrt R₀ ≤ Real.sqrt R₁ := Real.sqrt_le_sqrt hR₁_ge_R₀
      have hA_le_R₁ : A ≤ R₁ := by
        dsimp [R₁, y₁]; rw [hBL2]
        have hpos1 : 0 ≤ Lam ^ 2 * (1 - q / 16) := mul_nonneg (sq_nonneg Lam) (by linarith)
        linarith
      linarith [Real.sqrt_le_sqrt hA_le_R₁]
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have h2C_le : 2 * C * Real.sqrt R₁ ≤ 1 - 2 * (B * Lam ^ 2) := by
      have hsq : (2 * C * Real.sqrt R₁) ^ 2 ≤ (1 - 2 * (B * Lam ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hR₁_pos)]
        linarith [show (2 * C) ^ 2 * R₁ = 4 * C ^ 2 * R₁ by ring]
      calc
        2 * C * Real.sqrt R₁ = Real.sqrt ((2 * C * Real.sqrt R₁) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((1 - 2 * (B * Lam ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 - 2 * (B * Lam ^ 2) := Real.sqrt_sq (by linarith)
    have hBy₀_le : B * y₀ ≤ 2 * (B * Lam ^ 2) := by
      have h1 : B * y₀ ≤ B * Lam ^ 2 := mul_le_mul_of_nonneg_left hy_le hB_nn
      have h2 : 0 ≤ B * Lam ^ 2 := mul_nonneg hB_nn (sq_nonneg Lam)
      linarith
    have hsl0 : C * (Real.sqrt R₀ + Real.sqrt A) ≤ 1 - B * y₀ := by
      have hm1 := mul_le_mul_of_nonneg_left hRA_le hC_nn
      linarith
    have hsum0_pos : 0 < Real.sqrt R₀ + Real.sqrt A :=
      add_pos (Real.sqrt_pos.mpr hR₀_pos) (Real.sqrt_pos.mpr hA_pos)
    have hrat0 : (Real.sqrt R₀ - Real.sqrt A) * (Real.sqrt R₀ + Real.sqrt A) = y₀ * (1 - B * y₀) := by
      have hd : (Real.sqrt R₀ - Real.sqrt A) * (Real.sqrt R₀ + Real.sqrt A) = R₀ - A := by
        calc
          (Real.sqrt R₀ - Real.sqrt A) * (Real.sqrt R₀ + Real.sqrt A)
            = (Real.sqrt R₀) ^ 2 - (Real.sqrt A) ^ 2 := by ring
          _ = R₀ - A := by
              rw [Real.sq_sqrt (le_of_lt hR₀_pos), Real.sq_sqrt (le_of_lt hA_pos)]
      rw [hd, hR₀_sub_A]
    have hmul0 := mul_le_mul_of_nonneg_left hsl0 (sq_nonneg Amin)
    have hrew0 : y₀ * (C * (Real.sqrt R₀ + Real.sqrt A)) = (C * y₀) * (Real.sqrt R₀ + Real.sqrt A) := by
      dsimp [y₀]; ring
    rw [show Amin ^ 2 = y₀ from rfl, hrew0, ← hrat0] at hmul0
    have hgeA := le_of_mul_le_mul_right hmul0 hsum0_pos
    have hsA_eq : Real.sqrt A = Real.sqrt (39 * (m : ℝ) + 25) / 8 := by
      dsimp [A]; rw [Real.sqrt_div (by positivity)]
      have hs64 : Real.sqrt (64 : ℝ) = 8 := by
        have h : (64 : ℝ) = 8 ^ 2 := by norm_num
        rw [h, Real.sqrt_sq (by norm_num)]
      rw [hs64]
    linarith
  have heta_pos : 0 < Real.sqrt R₀ - C * y₀ :=
    lt_of_lt_of_le (by positivity) heta_ge_A
  have heta_max_lt : Real.sqrt R₁ - C * y₁ < (11 / 8 : ℝ) * Lam := by
    have hR₁_lt : R₁ < ((11 / 8 : ℝ) * Lam) ^ 2 := by
      dsimp [R₁, A, y₁]
      have h1 : Lam ^ 2 * (1 - B * Lam ^ 2) ≤ Lam ^ 2 := by
        have hBL_nn : 0 ≤ B * Lam ^ 2 := mul_nonneg hB_nn (sq_nonneg Lam)
        nlinarith [sq_nonneg Lam]
      have h2 : (39 * (m : ℝ) + 25) / 64 < (57 / 64 : ℝ) * Lam ^ 2 := by
        have h39 : 39 * (m : ℝ) + 25 ≤ (103 / 2 : ℝ) * (m : ℝ) := by linarith
        have h103 : (103 / 2 : ℝ) * (m : ℝ) ≤ (103 / 2 : ℝ) * Lam ^ 2 :=
          mul_le_mul_of_nonneg_left hsimons (by norm_num)
        nlinarith
      nlinarith
    have hsq_lt : Real.sqrt R₁ < (11 / 8 : ℝ) * Lam := by
      calc
        Real.sqrt R₁ < Real.sqrt (((11 / 8 : ℝ) * Lam) ^ 2) :=
          Real.sqrt_lt_sqrt (le_of_lt hR₁_pos) hR₁_lt
        _ = (11 / 8 : ℝ) * Lam := Real.sqrt_sq (by positivity)
    have hCy_nn : 0 ≤ C * y₁ := mul_nonneg (by dsimp [C]; positivity) (sq_nonneg Lam)
    linarith
  unfold generalMinimalEtaAtMin
  change 0 < Real.sqrt R₀ - C * y₀ ∧
    Real.sqrt R₀ - C * y₀ ≤ Real.sqrt R₁ - C * y₁ ∧
    Real.sqrt (39 * (m : ℝ) + 25) / 8 ≤ Real.sqrt R₀ - C * y₀ ∧
    Real.sqrt R₁ - C * y₁ < (11 / 8 : ℝ) * Lam
  exact ⟨heta_pos, by linarith, heta_ge_A, heta_max_lt⟩

/-- **Master Explicit Closed-Form `θ`-Parameterized Eigenvalue Lower Bound**
(conditional on `TwoDomainThirdOrderMinimalModel`):
In any `TwoDomainThirdOrderMinimalModel m Sigma`, for every `0 < θ ≤ 1`,
`sharpenedThirdOrderThetaEigenvalueBound m θ |A|_{min} Λ ≤ λ₁`. -/
theorem thirdOrder_theta_quarter_eigenvalue_theorem {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    {theta : ℝ} (htheta : 0 < theta) (htheta_le : theta ≤ 1) :
    sharpenedThirdOrderThetaEigenvalueBound m theta mdl.curvMin mdl.curvMax ≤ mdl.lamOne := by
  have hm : 2 ≤ m := mdl.hDim
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set Amin := mdl.curvMin
  set Lam := mdl.curvMax
  have hLam_nn : 0 ≤ Lam := le_trans mdl.hCurvMinNonneg mdl.hCurvMinLeMax
  have hLam_pos : 0 < Lam := by nlinarith [mdl.hSimons]
  set eps := 1 / (4 * Lam)
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have hepsL2 : Lam ^ 2 * eps ^ 2 = 1 / 16 := by
    dsimp [eps]
    have hL_ne : Lam ≠ 0 := ne_of_gt hLam_pos
    field_simp [hL_ne]
    ring
  have hgrad_nn : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2 ≤ 1 := by
    have h1 : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * (Lam ^ 2 * eps ^ 2) =
        (25 / 64 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) := by
      rw [hepsL2]; ring
    have hfrac_le : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; linarith
    calc
      (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2
        = (25 / 64 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) := by linarith
      _ ≤ (25 / 64 : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
      _ ≤ 1 := by norm_num
  have hq_lt_one : quarticCurvVarianceFactor m < 1 := (quarticCurvVarianceFactor_bounds hm).2
  have hquart_nn : quarticCurvVarianceFactor m * eps ^ 2 * Lam ^ 2 ≤ 1 := by
    have h1 : quarticCurvVarianceFactor m * eps ^ 2 * Lam ^ 2 =
        quarticCurvVarianceFactor m * (Lam ^ 2 * eps ^ 2) := by ring
    rw [h1, hepsL2]
    linarith
  -- Lower bound thirdOrderEtaProfile at both endpoints by generalMinimalEtaAtMin:
  have heta_end_ge :
      ∀ a : ℝ,
        generalMinimalEtaAtMin m a Lam ≤ thirdOrderEtaProfile m mdl.lamOne Lam eps (a ^ 2) := by
    intro a
    unfold generalMinimalEtaAtMin thirdOrderEtaProfile
    have hrad_ge :
        ((39 * (m : ℝ) + 25) / 64) +
            a ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * a ^ 2) ≤
          2 * mdl.lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) +
            a ^ 2 * (1 - quarticCurvVarianceFactor m * eps ^ 2 * a ^ 2) := by
      have hcgrad_eq :
          1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2 =
            (39 * (m : ℝ) + 25) / (64 * (m : ℝ)) := by
        have h2 : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2 =
            (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * (Lam ^ 2 * eps ^ 2) := by ring
        rw [h2, hepsL2]
        field_simp [ne_of_gt hm_pos]
        ring
      have hq_eq :
          quarticCurvVarianceFactor m * eps ^ 2 =
            quarticCurvVarianceFactor m / (16 * Lam ^ 2) := by
        dsimp [eps]
        field_simp [ne_of_gt hLam_pos]
        ring
      rw [hcgrad_eq, hq_eq]
      have h2lam : (m : ℝ) ≤ 2 * mdl.lamOne := by linarith [mdl.hChoiWang]
      have hmul := mul_le_mul_of_nonneg_right h2lam
        (by positivity : 0 ≤ (39 * (m : ℝ) + 25) / (64 * (m : ℝ)))
      have hsimp : (m : ℝ) * ((39 * (m : ℝ) + 25) / (64 * (m : ℝ))) = (39 * (m : ℝ) + 25) / 64 := by
        field_simp [ne_of_gt hm_pos]
      linarith
    have hsq_ge := Real.sqrt_le_sqrt hrad_ge
    dsimp [eps]
    linarith
  obtain ⟨heta_pos, heta_mono, _, heta_max_lt⟩ :=
    generalMinimalEtaAtMin_le_atMax hm mdl.hCurvMinNonneg mdl.hCurvMinLeMax mdl.hSimons
  have hmin_ge :
      generalMinimalEtaAtMin m Amin Lam ≤
        min (thirdOrderEtaProfile m mdl.lamOne Lam eps (Amin ^ 2))
            (thirdOrderEtaProfile m mdl.lamOne Lam eps (Lam ^ 2)) :=
    le_min (heta_end_ge Amin) (le_trans heta_mono (heta_end_ge Lam))
  have hmaster := thirdOrder_master_eigenvalue_bound mdl heps_pos htheta htheta_le hgrad_nn hquart_nn
    (le_trans (le_of_lt heta_pos) hmin_ge)
  set etaMin := generalMinimalEtaAtMin m Amin Lam
  have hlhs_ge :
      Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * etaMin +
          Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin * (2 * mdl.lamOne - (m : ℝ)) ≤
        2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne *
          min (thirdOrderEtaProfile m mdl.lamOne Lam eps (Amin ^ 2))
              (thirdOrderEtaProfile m mdl.lamOne Lam eps (Lam ^ 2)) := by
    have hlam_nn : 0 ≤ mdl.lamOne := by linarith [mdl.hChoiWang]
    have h1 := mul_le_mul_of_nonneg_left hmin_ge
      (mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) hlam_nn)
    have hsqrt_id :
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * (m : ℝ) = Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) := by
      calc
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * (m : ℝ)
          = Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Real.sqrt ((m : ℝ) ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hm_pos)]
        _ = Real.sqrt ((((m : ℝ) + 1) / (m : ℝ)) * (m : ℝ) ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) := by
              congr 1; field_simp [ne_of_gt hm_pos]
    have halg :
        2 * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * etaMin =
          (Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * (m : ℝ)) * etaMin +
            Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin * (2 * mdl.lamOne - (m : ℝ)) := by
      ring
    rw [hsqrt_id] at halg
    linarith
  -- Linearize 2 * lamOne^2 - 2 * m * lamOne + m^2 + m using m / 2 ≤ lamOne ≤ m:
  have hquad_lin :
      2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) ≤
        ((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 2 + ((m : ℝ) / 2) * (2 * mdl.lamOne - (m : ℝ)) := by
    have hdiff :
        (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 2 + ((m : ℝ) / 2) * (2 * mdl.lamOne - (m : ℝ))) -
            (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ)) =
          (mdl.lamOne - (m : ℝ) / 2) * (2 * ((m : ℝ) - mdl.lamOne)) := by
      ring
    have hnn : 0 ≤ (mdl.lamOne - (m : ℝ) / 2) * (2 * ((m : ℝ) - mdl.lamOne)) :=
      mul_nonneg (by linarith [mdl.hChoiWang]) (by linarith [mdl.hTakahashi])
    linarith
  set denom :=
    telescopingTubeTraceConst m Lam +
      4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam +
      (m : ℝ) / (4 * Lam) -
      Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin
  set numer :=
    Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * etaMin -
      (1 / (4 * Lam)) *
        ((m : ℝ) ^ 2 + 2 * (m : ℝ) +
          2 * (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))
  have hlin_ineq : numer ≤ (2 * mdl.lamOne - (m : ℝ)) * denom := by
    have hquad_add :
        2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
            (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) ≤
          ((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 2 + ((m : ℝ) / 2) * (2 * mdl.lamOne - (m : ℝ)) +
            (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) := by
      linarith [hquad_lin]
    have h2eps_mul := mul_le_mul_of_nonneg_left hquad_add (by positivity : 0 ≤ 2 * eps)
    have hinv_eps : (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) / eps =
        4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam := by
      dsimp [eps]
      field_simp [ne_of_gt hLam_pos]
    have heps_def : 2 * eps = 1 / (2 * Lam) := by dsimp [eps]; ring
    have hnum_half :
        (1 / (2 * Lam)) *
            (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 2 + ((m : ℝ) / 2) * (2 * mdl.lamOne - (m : ℝ)) +
              (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))) =
          (1 / (4 * Lam)) *
            ((m : ℝ) ^ 2 + 2 * (m : ℝ) +
              2 * (1 / theta - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))) +
          ((m : ℝ) / (4 * Lam)) * (2 * mdl.lamOne - (m : ℝ)) := by
      ring
    dsimp [numer, denom]
    rw [hinv_eps, heps_def] at hmaster
    rw [heps_def, hnum_half] at h2eps_mul
    have hrhs_dist :
        (2 * mdl.lamOne - (m : ℝ)) *
            (telescopingTubeTraceConst m Lam +
              4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam +
              (m : ℝ) / (4 * Lam) -
              Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin) =
          (2 * mdl.lamOne - (m : ℝ)) *
            (telescopingTubeTraceConst m Lam +
              4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam) +
            ((m : ℝ) / (4 * Lam)) * (2 * mdl.lamOne - (m : ℝ)) -
            Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin * (2 * mdl.lamOne - (m : ℝ)) := by
      ring
    rw [hrhs_dist]
    linarith [hlhs_ge, hmaster, h2eps_mul]
  -- Show 0 < denom!
  have hdenom_pos : 0 < denom := by
    have hC_pos : 0 < telescopingTubeTraceConst m Lam :=
      (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam_nn mdl.hSimons).1
    have heta_upper :
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin < 2 * Lam := by
      have hs_lt : Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) < 5 / 4 := by
        have hfrac_lt : ((m : ℝ) + 1) / (m : ℝ) < (5 / 4 : ℝ) ^ 2 := by
          rw [div_lt_iff₀ hm_pos]; linarith
        calc
          Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) < Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hfrac_lt
          _ = 5 / 4 := Real.sqrt_sq (by norm_num)
      calc
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin
          ≤ (5 / 4 : ℝ) * generalMinimalEtaAtMin m Lam Lam :=
            mul_le_mul (le_of_lt hs_lt) heta_mono (le_of_lt heta_pos) (by norm_num)
        _ < (5 / 4 : ℝ) * ((11 / 8 : ℝ) * Lam) :=
            mul_lt_mul_of_pos_left heta_max_lt (by norm_num)
        _ < 2 * Lam := by linarith
    have h4_gt : 2 * Lam < 4 * (((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3)) * Lam := by
      have hfrac_gt : (1 / 2 : ℝ) < ((m : ℝ) + 1 + 2 * theta) / ((m : ℝ) + 3) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      nlinarith
    have hm4_pos : 0 < (m : ℝ) / (4 * Lam) := by positivity
    dsimp [denom]
    linarith
  unfold sharpenedThirdOrderThetaEigenvalueBound
  change (m : ℝ) / 2 + numer / (2 * denom) ≤ mdl.lamOne
  have h2d_pos : 0 < 2 * denom := by linarith
  have hdiv : numer / (2 * denom) ≤ mdl.lamOne - (m : ℝ) / 2 := by
    rw [div_le_iff₀ h2d_pos]
    linarith
  linarith

/-- **Conditional General Embedded Minimal Hypersurface Eigenvalue Theorem**:
Every `TwoDomainThirdOrderMinimalModel m Sigma` satisfies
`sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`. -/
theorem thirdOrder_general_minimal_eigenvalue_theorem {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma) :
    sharpenedGeneralMinimalEigenvalueBound m mdl.curvMin mdl.curvMax ≤ mdl.lamOne :=
  thirdOrder_theta_quarter_eigenvalue_theorem mdl
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1)

set_option maxHeartbeats 800000 in
/-- **Simultaneous Universal Strict Improvement Over Both Y. Zhao (`arXiv:2603.20890v1`,
Theorem 1.1 & Eq. 68) and J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
For every dimension `m ≥ 2` and curvature bounds `0 ≤ A_{min} ≤ Λ` with `m ≤ Λ²`:
1. `zhaoMainTheoremEigenvalueBound m A_{min} Λ ≤ zhaoEqSixtyEightEigenvalueBound m A_{min} Λ`,
2. `zhaoEqSixtyEightEigenvalueBound m A_{min} Λ < sharpenedGeneralMinimalEigenvalueBound m A_{min} Λ`,
3. `yuSecondOrderLowerBound m Λ < sharpenedGeneralMinimalEigenvalueBound m A_{min} Λ`. -/
theorem sharpenedGeneralBound_strictly_improves_zhao_and_yu {m : ℕ} (hm : 2 ≤ m)
    {Amin Lam : ℝ} (hAmin : 0 ≤ Amin) (hAmin_le : Amin ≤ Lam) (hsimons : (m : ℝ) ≤ Lam ^ 2) :
    zhaoMainTheoremEigenvalueBound m Amin Lam ≤ zhaoEqSixtyEightEigenvalueBound m Amin Lam ∧
    zhaoEqSixtyEightEigenvalueBound m Amin Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam ∧
    yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hLam_pos : 0 < Lam := by
    rcases le_or_gt 0 Lam with hnn | hneg
    · nlinarith
    · linarith [le_trans hAmin hAmin_le]
  have hLam_ge_sqrtm : Real.sqrt (m : ℝ) ≤ Lam := by
    calc
      Real.sqrt (m : ℝ) ≤ Real.sqrt (Lam ^ 2) := Real.sqrt_le_sqrt hsimons
      _ = Lam := Real.sqrt_sq (le_of_lt hLam_pos)
  -- Part 1: zhaoMainTheoremEigenvalueBound ≤ zhaoEqSixtyEightEigenvalueBound.
  have hzhao_cs :
      zhaoMainTheoremEigenvalueBound m Amin Lam ≤ zhaoEqSixtyEightEigenvalueBound m Amin Lam := by
    unfold zhaoMainTheoremEigenvalueBound zhaoEqSixtyEightEigenvalueBound
    have hid :
        (11 / 100 : ℝ) * (15 * Amin ^ 2 + (39 * (m : ℝ)) / 4) -
            (Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 =
          (13 / 20 : ℝ) * (Amin - Real.sqrt (m : ℝ)) ^ 2 := by
      have hsm : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
      nlinarith [hsm]
    have hle_sq :
        (Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤
          (11 / 100 : ℝ) * (15 * Amin ^ 2 + (39 * (m : ℝ)) / 4) := by
      have hnn : 0 ≤ (13 / 20 : ℝ) * (Amin - Real.sqrt (m : ℝ)) ^ 2 := by positivity
      linarith
    have hs11_pos : (0 : ℝ) < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_ge :
        (10 / Real.sqrt 11) * (Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)) ≤
          Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by
      have h1 :
          Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ) ≤
            (Real.sqrt 11 / 10) * Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by
        have hlhs_nn : 0 ≤ Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ) := by positivity
        calc
          Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)
            = Real.sqrt ((Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)) ^ 2) :=
                (Real.sqrt_sq hlhs_nn).symm
          _ ≤ Real.sqrt ((11 / 100 : ℝ) * (15 * Amin ^ 2 + (39 * (m : ℝ)) / 4)) :=
                Real.sqrt_le_sqrt hle_sq
          _ = (Real.sqrt 11 / 10) * Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
                have hs100 : Real.sqrt (100 : ℝ) = 10 := by
                  have h100 : (100 : ℝ) = 10 ^ 2 := by norm_num
                  rw [h100, Real.sqrt_sq (by norm_num)]
                rw [hs100, add_comm (15 * Amin ^ 2) _]
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 / Real.sqrt 11)
      have hcancel : (10 / Real.sqrt 11) * (Real.sqrt 11 / 10) = 1 := by
        field_simp [ne_of_gt hs11_pos]
      calc
        (10 / Real.sqrt 11) * (Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ))
          ≤ (10 / Real.sqrt 11) * ((Real.sqrt 11 / 10) *
              Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2)) := hm1
        _ = ((10 / Real.sqrt 11) * (Real.sqrt 11 / 10)) *
              Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by ring
        _ = Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by rw [hcancel, one_mul]
    have hbr_le :
        ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) * Amin +
            (13 / (2 * Real.sqrt 11)) * Real.sqrt (m : ℝ) -
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1) ≤
          Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
            Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin -
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1) := by
      have hexp :
          ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) * Amin +
              (13 / (2 * Real.sqrt 11)) * Real.sqrt (m : ℝ) =
            (10 / Real.sqrt 11) * (Amin + (13 / 20 : ℝ) * Real.sqrt (m : ℝ)) -
              Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin := by
        field_simp [ne_of_gt hs11_pos]
        ring
      linarith
    have hpref_nn : 0 ≤ Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * Lam) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbr_le hpref_nn]
  -- Part 2: zhaoEqSixtyEightEigenvalueBound < sharpenedGeneralMinimalEigenvalueBound!
  set etaMin := generalMinimalEtaAtMin m Amin Lam
  have heta_gt_zhao :
      (1 / 4 : ℝ) * (Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
          Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin) < etaMin := by
    unfold etaMin generalMinimalEtaAtMin
    have hq_lt1 : quarticCurvVarianceFactor m < 1 := (quarticCurvVarianceFactor_bounds hm).2
    have hq_nn : 0 ≤ quarticCurvVarianceFactor m := (quarticCurvVarianceFactor_bounds hm).1
    have hAL_le : Amin ^ 2 ≤ Lam ^ 2 := pow_le_pow_left₀ hAmin hAmin_le 2
    have hq_term :
        (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2 ≤ 1 / 16 := by
      have h1 : (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2 ≤
          (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Lam ^ 2 :=
        mul_le_mul_of_nonneg_left hAL_le (div_nonneg hq_nn (by positivity))
      have h2 : (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Lam ^ 2 =
          quarticCurvVarianceFactor m / 16 := by
        have hL2_ne : Lam ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hLam_pos)
        field_simp [hL2_ne]
      linarith
    have hrad_gt :
        (1 / 16 : ℝ) * ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) <
          ((39 * (m : ℝ) + 25) / 64) +
            Amin ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2) := by
      have ha_coeff : (15 / 16 : ℝ) * Amin ^ 2 ≤
          Amin ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2) := by
        nlinarith [sq_nonneg Amin]
      linarith
    have hsqrt_gt :
        (1 / 4 : ℝ) * Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) <
          Real.sqrt (((39 * (m : ℝ) + 25) / 64) +
            Amin ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Amin ^ 2)) := by
      have hrew16 :
          (1 / 4 : ℝ) * Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) =
            Real.sqrt ((1 / 16 : ℝ) * ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hs16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
          have h : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
          rw [h, Real.sqrt_sq (by norm_num)]
        rw [hs16]
      rw [hrew16]
      exact Real.sqrt_lt_sqrt (by positivity) hrad_gt
    have hsub_le :
        (1 / (4 * Lam)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin ^ 2 ≤
          (1 / 4 : ℝ) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin := by
      have hAmin2 : Amin ^ 2 ≤ Amin * Lam := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hAmin_le hAmin
      have hfac : 0 ≤ (1 / (4 * Lam)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hAmin2 hfac
      have hcancel :
          (1 / (4 * Lam)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * (Amin * Lam) =
            (1 / 4 : ℝ) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin := by
        field_simp [ne_of_gt hLam_pos]
      linarith
    linarith
  have hpen_le :
      (1 / (4 * Lam)) * ((m : ℝ) ^ 2 + 2 * (m : ℝ)) ≤
        (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) *
          (((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)) := by
    have hrhs_simp :
        Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * (((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)) =
          Real.sqrt (m : ℝ) * ((m : ℝ) + 2) := by
      rw [Real.sqrt_mul (le_of_lt hm_pos)]
      have hsmp_ne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmp1_pos)
      field_simp [hsmp_ne]
    rw [mul_assoc, hrhs_simp]
    have hinv_le : 1 / (4 * Lam) ≤ 1 / (4 * Real.sqrt (m : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc
      (1 / (4 * Lam)) * ((m : ℝ) ^ 2 + 2 * (m : ℝ))
        ≤ (1 / (4 * Real.sqrt (m : ℝ))) * ((m : ℝ) ^ 2 + 2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (1 / 4 : ℝ) * (Real.sqrt (m : ℝ) * ((m : ℝ) + 2)) := by
          have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
          have hsm_sq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
          field_simp [ne_of_gt hsm_pos]
          nlinarith [hsm_sq]
  -- Also prove Zhao's Eq. 68 bracket is strictly positive for all m ≥ 2, Amin ≥ 0:
  have hzhao_br_pos :
      0 < Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
          Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin -
          ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1) := by
    -- Notice (√(39m/4 + 15 a²) - √((m+1)/m) a)² ≤ ... even simpler: bound from below at a = 0!
    -- For a ≥ 0: (14 * a)² ≤ ... wait: check (√(39m/4 + 15 a²))² - (√(39m/4) + √((m+1)/m) a)²?
    -- Better: √(39m/4 + 15 a²) ≥ √(39m/4) * ... no, by Cauchy-Schwarz on ℝ²:
    -- (√(39m/4) * 1 + √15 * a)² ≤ (1 + 1/8) * (39m/4 + 15 * 8 * a²)? Wait:
    -- Direct square: (√((m+1)/m) * a + ((m+2)/√(m+1)))² < 39m/4 + 15 a² !!
    have hsq_lt :
        (Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin +
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)) ^ 2 <
          (39 * (m : ℝ)) / 4 + 15 * Amin ^ 2 := by
      -- Expand LHS via Young: (u + v)² ≤ (1 + 1) * u² + (1 + 1) * v² = 2 * ((m+1)/m) * a² + 2 * (m+2)²/(m+1)!
      -- Wait: at m = 2: 2 * (3/2) = 3 < 15, AND 2 * 16 / 3 = 32 / 3 = 10.667 < 39 * 2 / 4 = 19.5!!
      -- YES!! (u + v)² ≤ 2 u² + 2 v² WORKS FOR ALL m ≥ 2 IN ONE LINE!!
      set u := Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin
      set v := ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)
      have hy2 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by linarith [sq_nonneg (u - v)]
      have hu2 : 2 * u ^ 2 ≤ 3 * Amin ^ 2 := by
        dsimp [u]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h32 : ((m : ℝ) + 1) / (m : ℝ) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        nlinarith [sq_nonneg Amin]
      have hv2 : 2 * v ^ 2 < (39 * (m : ℝ)) / 4 := by
        dsimp [v]
        rw [div_pow, Real.sq_sqrt (le_of_lt hmp1_pos)]
        rw [mul_div_assoc', div_lt_div_iff₀ hmp1_pos (by norm_num)]
        nlinarith
      nlinarith [sq_nonneg Amin]
    have hlhs_nn :
        0 ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin +
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1) := by positivity
    have hlt_sqrt :
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin +
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1) <
          Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) := by
      calc
        _ = Real.sqrt ((Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin +
              ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)) ^ 2) :=
            (Real.sqrt_sq hlhs_nn).symm
        _ < Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith
  set numer1 :=
    Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * etaMin -
      (1 / (4 * Lam)) * ((m : ℝ) ^ 2 + 2 * (m : ℝ))
  set denom1 :=
    telescopingTubeTraceConst m Lam + 4 * Lam + (m : ℝ) / (4 * Lam) -
      Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin
  have hnumer1_gt :
      (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) *
          (Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
            Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin -
            ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)) < numer1 := by
    have hs_pos : 0 < Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
    have hm1 := mul_lt_mul_of_pos_left heta_gt_zhao hs_pos
    dsimp [numer1]
    nlinarith [hm1, hpen_le]
  -- Bound 0 < denom1 < 6 * √(m / (m - 1)) * Lam:
  obtain ⟨heta_pos, heta_mono, heta_ge_at0, heta_max_lt⟩ :=
    generalMinimalEtaAtMin_le_atMax hm hAmin hAmin_le hsimons
  have hdenom1_pos : 0 < denom1 := by
    have hC_pos := (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm (le_of_lt hLam_pos) hsimons).1
    have hs_lt : Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) < 5 / 4 := by
      have hfrac_lt : ((m : ℝ) + 1) / (m : ℝ) < (5 / 4 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hm_pos]; linarith
      calc
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) < Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hfrac_lt
        _ = 5 / 4 := Real.sqrt_sq (by norm_num)
    have hprod_lt : Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin < 2 * Lam := by
      calc
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin
          ≤ (5 / 4 : ℝ) * generalMinimalEtaAtMin m Lam Lam :=
            mul_le_mul (le_of_lt hs_lt) heta_mono (le_of_lt heta_pos) (by norm_num)
        _ < (5 / 4 : ℝ) * ((11 / 8 : ℝ) * Lam) :=
            mul_lt_mul_of_pos_left heta_max_lt (by norm_num)
        _ < 2 * Lam := by linarith
    have hm4_pos : 0 < (m : ℝ) / (4 * Lam) := by positivity
    dsimp [denom1]; linarith
  have hdenom1_lt_zhao : denom1 < 6 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam := by
    have hC_lt := (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm (le_of_lt hLam_pos) hsimons).2.2
    unfold zhaoTubeTraceConst at hC_lt
    have h4_lt : 4 * Lam < 4 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam := by
      have hs_gt1 : 1 < Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) :=
            Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hm1_pos).mpr (by linarith))
      nlinarith
    have htail_neg : (m : ℝ) / (4 * Lam) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin < 0 := by
      have hm4_le : (m : ℝ) / (4 * Lam) ≤ Real.sqrt (m : ℝ) / 4 := by
        have h1 : (m : ℝ) / (4 * Lam) ≤ (m : ℝ) / (4 * Real.sqrt (m : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) (by linarith)
        have h2 : (m : ℝ) / (4 * Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) / 4 := by
          have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
          have hs_sq := Real.sq_sqrt (le_of_lt hm_pos)
          field_simp [hs_ne]; nlinarith
        linarith
      have hs_ge1 : 1 ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) :=
            Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr (by linarith))
      have heta_gt_quarter : Real.sqrt (m : ℝ) / 4 < Real.sqrt (39 * (m : ℝ) + 25) / 8 := by
        have hsq : 4 * (m : ℝ) < 39 * (m : ℝ) + 25 := by linarith
        have hsq2 : 2 * Real.sqrt (m : ℝ) < Real.sqrt (39 * (m : ℝ) + 25) := by
          have h2rew : 2 * Real.sqrt (m : ℝ) = Real.sqrt (4 * (m : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num)]
            have hs4 : Real.sqrt (4 : ℝ) = 2 := by
              have h : (4 : ℝ) = 2 ^ 2 := by norm_num
              rw [h, Real.sqrt_sq (by norm_num)]
            rw [hs4]
          rw [h2rew]
          exact Real.sqrt_lt_sqrt (by positivity) hsq
        linarith
      have hprod_ge :
          Real.sqrt (39 * (m : ℝ) + 25) / 8 ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin := by
        calc
          Real.sqrt (39 * (m : ℝ) + 25) / 8 = 1 * (Real.sqrt (39 * (m : ℝ) + 25) / 8) :=
            (one_mul _).symm
          _ ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * etaMin :=
            mul_le_mul hs_ge1 heta_ge_at0 (by positivity) (by positivity)
      linarith
    dsimp [denom1]
    linarith
  have hsharp_eq :
      sharpenedGeneralMinimalEigenvalueBound m Amin Lam = (m : ℝ) / 2 + numer1 / (2 * denom1) := by
    unfold sharpenedGeneralMinimalEigenvalueBound sharpenedThirdOrderThetaEigenvalueBound
    have hth1 : ((m : ℝ) + 1 + 2 * (1 : ℝ)) / ((m : ℝ) + 3) = 1 := by
      have hne : (m : ℝ) + 3 ≠ 0 := by linarith
      field_simp [hne]; ring
    dsimp [numer1, denom1, etaMin]
    rw [hth1]
    simp only [div_one, sub_self, mul_zero, zero_mul, add_zero, mul_one]
  have hstrict_zhao :
      zhaoEqSixtyEightEigenvalueBound m Amin Lam <
        sharpenedGeneralMinimalEigenvalueBound m Amin Lam := by
    rw [hsharp_eq]
    unfold zhaoEqSixtyEightEigenvalueBound
    set Zbr :=
      Real.sqrt ((39 * (m : ℝ)) / 4 + 15 * Amin ^ 2) -
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Amin -
        ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 1)
    have hzhao_rew :
        (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * Lam)) * Zbr =
          ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * Zbr) /
            (12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam) := by
      have hprod_sqrt :
          Real.sqrt ((m : ℝ) ^ 2 - 1) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) =
            Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [← Real.sqrt_mul (by nlinarith)]
        congr 1
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
        field_simp [hm1_ne]; ring
      have hs_pos : 0 < Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := Real.sqrt_pos.mpr (by positivity)
      rw [← hprod_sqrt]
      field_simp [ne_of_gt hLam_pos, ne_of_gt hs_pos]
      ring
    rw [hzhao_rew]
    have hgap_lt :
        ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * Zbr) /
            (12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam) <
          numer1 / (2 * denom1) := by
      have hznum_pos : 0 < (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * Zbr :=
        mul_pos (by positivity) hzhao_br_pos
      have h2d_lt : 2 * denom1 < 12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam := by linarith
      calc
        ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * Zbr) /
            (12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam)
          < ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * Zbr) / (2 * denom1) :=
            div_lt_div_of_pos_left hznum_pos (by linarith) h2d_lt
        _ < numer1 / (2 * denom1) :=
            div_lt_div_of_pos_right hnumer1_gt (by linarith)
    linarith
  -- Part 3: yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam!
  have hstrict_yu :
      yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam := by
    rw [hsharp_eq]
    unfold yuSecondOrderLowerBound
    -- Bound Yu's gap from above by (m * √m) / (108 * Lam):
    have hyu_lt :
        (m : ℝ) ^ 2 / (27 * (Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam) ^ 2) <
          ((m : ℝ) * Real.sqrt (m : ℝ)) / (108 * Lam) := by
      have hB_gt : 2 * Lam < Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam := by
        have hs_gt : Lam < Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) := by
          calc
            Lam = Real.sqrt (Lam ^ 2) := (Real.sqrt_sq (le_of_lt hLam_pos)).symm
            _ < Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) :=
              Real.sqrt_lt_sqrt (sq_nonneg Lam) (by linarith)
        linarith
      have hden_gt :
          108 * Real.sqrt (m : ℝ) * Lam <
            27 * (Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam) ^ 2 := by
        have h1 : 4 * Lam ^ 2 < (Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam) ^ 2 := by nlinarith
        have h2 : Real.sqrt (m : ℝ) * Lam ≤ Lam ^ 2 := by nlinarith [hLam_ge_sqrtm]
        nlinarith
      have hrw :
          ((m : ℝ) * Real.sqrt (m : ℝ)) / (108 * Lam) =
            (m : ℝ) ^ 2 / (108 * Real.sqrt (m : ℝ) * Lam) := by
        have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hs_sq := Real.sq_sqrt (le_of_lt hm_pos)
        field_simp [ne_of_gt hLam_pos, ne_of_gt hs_pos]
        nlinarith
      rw [hrw]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
    -- Bound numer1 / (2 * denom1) from below by > (m * √m) / (108 * Lam):
    have hour_gt :
        ((m : ℝ) * Real.sqrt (m : ℝ)) / (108 * Lam) < numer1 / (2 * denom1) := by
      have hnum_ge :
          (Real.sqrt (m : ℝ) * (4 * (m : ℝ) + 1)) / 8 < numer1 := by
        have hsq_39 :
            (6 * (m : ℝ) + 5) ^ 2 < ((m : ℝ) + 1) * (39 * (m : ℝ) + 25) := by
          nlinarith
        have hsqrt_39 :
            6 * (m : ℝ) + 5 < Real.sqrt (((m : ℝ) + 1) * (39 * (m : ℝ) + 25)) := by
          calc
            6 * (m : ℝ) + 5 = Real.sqrt ((6 * (m : ℝ) + 5) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
            _ < Real.sqrt (((m : ℝ) + 1) * (39 * (m : ℝ) + 25)) :=
              Real.sqrt_lt_sqrt (sq_nonneg _) hsq_39
        have hprod_ge :
            (Real.sqrt (m : ℝ) * (6 * (m : ℝ) + 5)) / 8 <
              Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * etaMin := by
          have h1 :
              Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * (Real.sqrt (39 * (m : ℝ) + 25) / 8) =
                (Real.sqrt (m : ℝ) * Real.sqrt (((m : ℝ) + 1) * (39 * (m : ℝ) + 25))) / 8 := by
            rw [Real.sqrt_mul (le_of_lt hm_pos), Real.sqrt_mul (le_of_lt hmp1_pos)]
            ring
          have hm1 := mul_le_mul_of_nonneg_left heta_ge_at0
            (by positivity : 0 ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))
          rw [h1] at hm1
          have hm2 :
              (Real.sqrt (m : ℝ) * (6 * (m : ℝ) + 5)) / 8 <
                (Real.sqrt (m : ℝ) * Real.sqrt (((m : ℝ) + 1) * (39 * (m : ℝ) + 25))) / 8 := by
            have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
            nlinarith [mul_lt_mul_of_pos_left hsqrt_39 hs_pos]
          linarith
        have hpen_ub :
            (1 / (4 * Lam)) * ((m : ℝ) ^ 2 + 2 * (m : ℝ)) ≤
              (Real.sqrt (m : ℝ) * (2 * (m : ℝ) + 4)) / 8 := by
          have hinv_le : 1 / (4 * Lam) ≤ 1 / (4 * Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          calc
            (1 / (4 * Lam)) * ((m : ℝ) ^ 2 + 2 * (m : ℝ))
              ≤ (1 / (4 * Real.sqrt (m : ℝ))) * ((m : ℝ) ^ 2 + 2 * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hinv_le (by positivity)
            _ = (Real.sqrt (m : ℝ) * (2 * (m : ℝ) + 4)) / 8 := by
                have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
                have hs_sq := Real.sq_sqrt (le_of_lt hm_pos)
                field_simp [ne_of_gt hs_pos]; nlinarith
        dsimp [numer1]
        linarith
      -- Compare ((√m * (4 m + 1)) / 8) / (12 * √(m / (m - 1)) * Lam) > (m * √m) / (108 * Lam)!
      have hmid_gt :
          ((m : ℝ) * Real.sqrt (m : ℝ)) / (108 * Lam) <
            ((Real.sqrt (m : ℝ) * (4 * (m : ℝ) + 1)) / 8) /
              (12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        -- Simplify to 8 * m * √(m / (m - 1)) < 9 * (4 * m + 1), i.e. 64 * m^3 < 81 * (m - 1) * (4 * m + 1)^2!
        have hpoly :
            (64 * (m : ℝ) ^ 3) < 81 * ((m : ℝ) - 1) * (4 * (m : ℝ) + 1) ^ 2 := by
          set m2 := (m : ℝ) - 2
          have hm2_nn : 0 ≤ m2 := by dsimp [m2]; linarith
          have hid :
              81 * ((m : ℝ) - 1) * (4 * (m : ℝ) + 1) ^ 2 - 64 * (m : ℝ) ^ 3 =
                1232 * m2 ^ 3 + 6744 * m2 ^ 2 + 11625 * m2 + 6049 := by
            dsimp [m2]; ring
          have hpos : 0 < 1232 * m2 ^ 3 + 6744 * m2 ^ 2 + 11625 * m2 + 6049 := by positivity
          linarith
        have hineq_core :
            8 * (m : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) < 9 * (4 * (m : ℝ) + 1) := by
          have hl_nn : 0 ≤ 8 * (m : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by positivity
          have hsq :
              (8 * (m : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))) ^ 2 <
                (9 * (4 * (m : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hrw : (8 * (m : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) - 1)) =
                (64 * (m : ℝ) ^ 3) / ((m : ℝ) - 1) := by ring
            rw [hrw, div_lt_iff₀ hm1_pos]
            linarith
          calc
            8 * (m : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))
              = Real.sqrt ((8 * (m : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))) ^ 2) :=
                  (Real.sqrt_sq hl_nn).symm
            _ < Real.sqrt ((9 * (4 * (m : ℝ) + 1)) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
            _ = 9 * (4 * (m : ℝ) + 1) := Real.sqrt_sq (by positivity)
        have hfac_pos : 0 < 12 * Real.sqrt (m : ℝ) * Lam := by positivity
        have hm1 := mul_lt_mul_of_pos_right hineq_core hfac_pos
        linarith
      have h2d_lt : 2 * denom1 < 12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam := by linarith
      calc
        ((m : ℝ) * Real.sqrt (m : ℝ)) / (108 * Lam)
          < ((Real.sqrt (m : ℝ) * (4 * (m : ℝ) + 1)) / 8) /
              (12 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam) := hmid_gt
        _ < ((Real.sqrt (m : ℝ) * (4 * (m : ℝ) + 1)) / 8) / (2 * denom1) :=
            div_lt_div_of_pos_left (by positivity) (by linarith) h2d_lt
        _ < numer1 / (2 * denom1) :=
            div_lt_div_of_pos_right hnum_ge (by linarith)
    linarith
  exact ⟨hzhao_cs, hstrict_zhao, hstrict_yu⟩

/-! ## Section: Constant-`|A|` Chern-Problem Dimension-Only Gap & Steklov Volume Bounds -/

/-- Explicit dimension-only gap coefficient `c_m^⋆` for closed embedded minimal hypersurfaces
`Σ^m ⊂ S^{m+1}` of constant second fundamental form norm `|A| ≥ √m` (advancing Zhao's Open Problem,
`arXiv:2603.20890v1`, lines 140-146), obtained via zero-calculus concave/convex endpoint bounds in
`u = m / |A|² ∈ (0, 1]` at `θ = 3 / 4`, `ε = 1 / (4 |A|)`. -/
noncomputable def sharpenedChernConstantCurvCoeff (m : ℕ) : ℝ :=
  let am := (39 * (m : ℝ) + 25) / (64 * (m : ℝ))
  let bm := 1 - quarticCurvVarianceFactor m / 16
  let smp := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  let dm := (1 / 4 : ℝ) *
    (((m : ℝ) + 2) / (m : ℝ) +
      (2 / 3 : ℝ) * (((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 3))))
  let gzero := smp * (Real.sqrt bm - (1 / 4 : ℝ) * smp)
  let gone := smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp) - dm
  let hzero := -gzero
  let hone := (1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp)
  let denMax :=
    sharpTelescopingSlope m +
      (2 * (2 * (m : ℝ) + 5)) / ((m : ℝ) + 3) +
      max hzero hone
  min gzero gone / (2 * denMax)

/-- Y. Zhao's constant-`|A|` normalized dimension-only gap coefficient `(λ₁ - m / 2) / m`
(`arXiv:2603.20890v1`, Theorem 1.2):
`(√(m² - 1) / (48 m)) * (10 / √11 - √((m + 1) / m))`. -/
noncomputable def zhaoConstantCurvChernCoeff (m : ℕ) : ℝ :=
  (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * (m : ℝ))) *
    ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ)))

set_option maxHeartbeats 800000 in
/-- **Conditional Constant-`|A|` Third-Order Bochner-Reilly Method Coefficient Theorem**:
For every `TwoDomainThirdOrderMinimalModel m Sigma` with constant `|A|` (`curvMin = curvMax`),
`((1 / 2 : ℝ) + sharpenedChernConstantCurvCoeff m) * (m : ℝ) ≤ λ₁` uniformly across all
`|A| ≥ √m` (sharpening Y. Zhao's local third-order Bochner-Reilly method bound
`arXiv:2603.20890v1`, Theorem 1.2 within `TwoDomainThirdOrderMinimalModel`; note that in the
geometric constant scalar curvature / constant-`|A|²` setting, X. Chen `arXiv:2611.26893v2`
reports the full eigenvalue `λ₁ = m` via spherical single-layer potentials and heat-kernel
comparison). -/
theorem thirdOrder_constantCurvature_chern_gap_theorem {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    (hconst : mdl.curvMin = mdl.curvMax) :
    ((1 / 2 : ℝ) + sharpenedChernConstantCurvCoeff m) * (m : ℝ) ≤ mdl.lamOne := by
  have hm : 2 ≤ m := mdl.hDim
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hbase := thirdOrder_theta_quarter_eigenvalue_theorem mdl
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
  rw [hconst] at hbase
  set Lam := mdl.curvMax
  have hLam_nn : 0 ≤ Lam := by rw [← hconst]; exact mdl.hCurvMinNonneg
  have hLam_pos : 0 < Lam := by nlinarith [mdl.hSimons]
  set u := (m : ℝ) / Lam ^ 2
  have hu_pos : 0 < u := div_pos hm_pos (sq_pos_of_pos hLam_pos)
  have hu_le1 : u ≤ 1 := (div_le_one (sq_pos_of_pos hLam_pos)).mpr mdl.hSimons
  have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu_pos, hu_le1⟩
  set am := (39 * (m : ℝ) + 25) / (64 * (m : ℝ))
  set bm := 1 - quarticCurvVarianceFactor m / 16
  set smp := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  set dm := (1 / 4 : ℝ) *
    (((m : ℝ) + 2) / (m : ℝ) +
      (2 / 3 : ℝ) * (((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 3))))
  have ham_pos : 0 < am := by dsimp [am]; positivity
  have hq_nn : 0 ≤ quarticCurvVarianceFactor m := (quarticCurvVarianceFactor_bounds hm).1
  have hq_lt1 : quarticCurvVarianceFactor m < 1 := (quarticCurvVarianceFactor_bounds hm).2
  have hbm_pos : 0 < bm := by dsimp [bm]; linarith
  have hsmp_pos : 0 < smp := Real.sqrt_pos.mpr (by positivity)
  have hsmp_sq : smp ^ 2 = ((m : ℝ) + 1) / (m : ℝ) := Real.sq_sqrt (by positivity)
  -- Express generalMinimalEtaAtMin m Lam Lam = Lam * (√(am * u + bm) - (1 / 4) * smp):
  have heta_eq :
      generalMinimalEtaAtMin m Lam Lam =
        Lam * (Real.sqrt (am * u + bm) - (1 / 4 : ℝ) * smp) := by
    unfold generalMinimalEtaAtMin
    have hrad :
        ((39 * (m : ℝ) + 25) / 64) +
            Lam ^ 2 * (1 - (quarticCurvVarianceFactor m / (16 * Lam ^ 2)) * Lam ^ 2) =
          Lam ^ 2 * (am * u + bm) := by
      dsimp [am, bm, u]
      have hL_ne : Lam ≠ 0 := ne_of_gt hLam_pos
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hL_ne, hm_ne]
    rw [hrad, Real.sqrt_mul (sq_nonneg Lam), Real.sqrt_sq hLam_nn]
    dsimp [smp]
    field_simp [ne_of_gt hLam_pos]
  -- Step 1: Concave lower bound on numer / (m * Lam):
  set gzero := smp * (Real.sqrt bm - (1 / 4 : ℝ) * smp)
  set gone := smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp) - dm
  set numer :=
    Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * generalMinimalEtaAtMin m Lam Lam -
      (1 / (4 * Lam)) *
        ((m : ℝ) ^ 2 + 2 * (m : ℝ) +
          2 * (1 / (3 / 4 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))
  have hnumer_eq :
      numer =
        (m : ℝ) * Lam *
          (smp * (Real.sqrt (bm + am * u) - (dm / smp) * u - (1 / 4 : ℝ) * smp)) := by
    dsimp [numer]
    rw [heta_eq]
    have hmp_sqrt : Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) = (m : ℝ) * smp := by
      dsimp [smp]
      calc
        Real.sqrt ((m : ℝ) * ((m : ℝ) + 1))
          = Real.sqrt ((m : ℝ) ^ 2 * (((m : ℝ) + 1) / (m : ℝ))) := by
              congr 1; field_simp [ne_of_gt hm_pos]
        _ = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) :=
              Real.sqrt_mul (sq_nonneg _) _
        _ = (m : ℝ) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by
              rw [Real.sqrt_sq (le_of_lt hm_pos)]
    rw [hmp_sqrt, add_comm bm (am * u)]
    dsimp [dm, u]
    have hL_ne : Lam ≠ 0 := ne_of_gt hLam_pos
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hs_ne : smp ≠ 0 := ne_of_gt hsmp_pos
    have hm3_ne : (m : ℝ) + 3 ≠ 0 := by linarith
    field_simp [hL_ne, hm_ne, hs_ne, hm3_ne]
    ring
  have hconc_num := concave_sqrt_quad_endpoint_min
    (A := bm) (E := am) (B := 0) (C := dm / smp) (D := (1 / 4 : ℝ) * smp)
    (yzero := 0) (yone := 1) (y := u)
    (le_refl 0) hu_icc (by linarith) (by linarith)
  simp only [zero_mul, sub_zero, mul_zero, mul_one, add_zero] at hconc_num
  have hnumer_ge : min gzero gone * ((m : ℝ) * Lam) ≤ numer := by
    rw [hnumer_eq]
    have hmul_smp := mul_le_mul_of_nonneg_left hconc_num (le_of_lt hsmp_pos)
    have hmin_smp :
        smp * min (Real.sqrt bm - (1 / 4 : ℝ) * smp)
                  (Real.sqrt (bm + am) - dm / smp - (1 / 4 : ℝ) * smp) =
          min gzero gone := by
      have he1 :
          smp * (Real.sqrt (bm + am) - dm / smp - (1 / 4 : ℝ) * smp) = gone := by
        dsimp [gone]
        rw [add_comm bm am]
        field_simp [ne_of_gt hsmp_pos]
        ring
      rcases le_total
        (Real.sqrt bm - (1 / 4 : ℝ) * smp)
        (Real.sqrt (bm + am) - dm / smp - (1 / 4 : ℝ) * smp) with hle | hle
      · rw [min_eq_left hle]
        have hm1 := mul_le_mul_of_nonneg_left hle (le_of_lt hsmp_pos)
        rw [he1] at hm1
        exact (min_eq_left hm1).symm
      · rw [min_eq_right hle, he1]
        have hm1 := mul_le_mul_of_nonneg_left hle (le_of_lt hsmp_pos)
        rw [he1] at hm1
        exact (min_eq_right hm1).symm
    rw [hmin_smp] at hmul_smp
    have hmL_nn : 0 ≤ (m : ℝ) * Lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hmul_smp hmL_nn]
  -- Step 2: Convex upper bound on denom / Lam:
  set hzero := -gzero
  set hone := (1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp)
  set denMax :=
    sharpTelescopingSlope m +
      (2 * (2 * (m : ℝ) + 5)) / ((m : ℝ) + 3) +
      max hzero hone
  set denom :=
    telescopingTubeTraceConst m Lam +
      4 * (((m : ℝ) + 1 + 2 * (3 / 4 : ℝ)) / ((m : ℝ) + 3)) * Lam +
      (m : ℝ) / (4 * Lam) -
      smp * generalMinimalEtaAtMin m Lam Lam
  have hdenom_le : denom ≤ denMax * Lam := by
    have htele := telescopingTubeTraceConst_le_sharpTelescopingSlope hm hLam_nn mdl.hSimons
    have hconv := convex_neg_sqrt_linear_endpoint_max
      (A := am) (B := bm) (C := (1 / 4 : ℝ)) (D := (1 / 4 : ℝ) * smp ^ 2) (K := smp)
      (uzero := 0) (uone := 1) (u := u)
      (le_of_lt hsmp_pos) hu_icc (by linarith) (by linarith)
    simp only [mul_zero, zero_add, mul_one] at hconv
    have hh0 : (1 / 4 : ℝ) * smp ^ 2 - smp * Real.sqrt bm = hzero := by
      dsimp [hzero, gzero]; ring
    have hh1 : (1 / 4 : ℝ) + (1 / 4 : ℝ) * smp ^ 2 - smp * Real.sqrt (am + bm) = hone := by
      dsimp [hone]; ring
    rw [hh0, hh1] at hconv
    have htail_eq :
        (m : ℝ) / (4 * Lam) - smp * generalMinimalEtaAtMin m Lam Lam =
          Lam * ((1 / 4 : ℝ) * u + (1 / 4 : ℝ) * smp ^ 2 - smp * Real.sqrt (am * u + bm)) := by
      rw [heta_eq]
      dsimp [u]
      field_simp [ne_of_gt hLam_pos]
      ring
    have h4_eq :
        4 * (((m : ℝ) + 1 + 2 * (3 / 4 : ℝ)) / ((m : ℝ) + 3)) =
          (2 * (2 * (m : ℝ) + 5)) / ((m : ℝ) + 3) := by
      have hm3_ne : (m : ℝ) + 3 ≠ 0 := by linarith
      field_simp [hm3_ne]; ring
    have hmul_conv := mul_le_mul_of_nonneg_left hconv hLam_nn
    have h4L :
        4 * (((m : ℝ) + 1 + 2 * (3 / 4 : ℝ)) / ((m : ℝ) + 3)) * Lam =
          ((2 * (2 * (m : ℝ) + 5)) / ((m : ℝ) + 3)) * Lam := by
      rw [h4_eq]
    dsimp [denom, denMax]
    linarith [htele, htail_eq, h4L, hmul_conv]
  -- Show 0 < denom and 0 ≤ min gzero gone:
  have hbm_ge : (15 / 16 : ℝ) ≤ bm := by dsimp [bm]; linarith
  have hsqrt_bm_ge : (30 / 31 : ℝ) ≤ Real.sqrt bm := by
    have hsq : (30 / 31 : ℝ) ^ 2 ≤ bm := by linarith [show (30 / 31 : ℝ) ^ 2 ≤ 15 / 16 by norm_num]
    calc
      (30 / 31 : ℝ) = Real.sqrt ((30 / 31 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt bm := Real.sqrt_le_sqrt hsq
  have hsmp_lt : smp < 5 / 4 := by
    have hf : ((m : ℝ) + 1) / (m : ℝ) < (5 / 4 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hm_pos]; linarith
    calc
      smp < Real.sqrt ((5 / 4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hf
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  have hgzero_pos : 0 < gzero := by
    dsimp [gzero]
    exact mul_pos hsmp_pos (by linarith)
  have hgone_pos : 0 < gone := by
    have hambm_ge : (99 / 64 : ℝ) ≤ am + bm := by
      have ham_ge : (39 / 64 : ℝ) ≤ am := by
        dsimp [am]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hsqrt_ab : (99 / 80 : ℝ) ≤ Real.sqrt (am + bm) := by
      have hsq : (99 / 80 : ℝ) ^ 2 ≤ am + bm := by
        linarith [show (99 / 80 : ℝ) ^ 2 ≤ 99 / 64 by norm_num]
      calc
        (99 / 80 : ℝ) = Real.sqrt ((99 / 80 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (am + bm) := Real.sqrt_le_sqrt hsq
    have hsmp_ge1 : 1 ≤ smp := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ smp := Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr (by linarith))
    have hdm_le : dm ≤ 11 / 20 := by
      dsimp [dm]
      have h1 : ((m : ℝ) + 2) / (m : ℝ) ≤ 2 := by rw [div_le_iff₀ hm_pos]; linarith
      have h2 : ((m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 3)) ≤ 3 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    dsimp [gone]
    have h1 : 1 * ((99 / 80 : ℝ) - (1 / 4 : ℝ) * (5 / 4 : ℝ)) ≤
        smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp) :=
      mul_le_mul hsmp_ge1 (by linarith) (by norm_num) (le_of_lt hsmp_pos)
    linarith
  have hmin_pos : 0 < min gzero gone := lt_min hgzero_pos hgone_pos
  have hdenom_pos : 0 < denom := by
    have hC_pos := (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam_nn mdl.hSimons).1
    obtain ⟨heta_pos, _, _, heta_lt⟩ :=
      generalMinimalEtaAtMin_le_atMax hm hLam_nn (le_refl Lam) mdl.hSimons
    have hprod_lt : smp * generalMinimalEtaAtMin m Lam Lam < 2 * Lam := by
      calc
        smp * generalMinimalEtaAtMin m Lam Lam
          ≤ (5 / 4 : ℝ) * generalMinimalEtaAtMin m Lam Lam :=
            mul_le_mul_of_nonneg_right (le_of_lt hsmp_lt) (le_of_lt heta_pos)
        _ < (5 / 4 : ℝ) * ((11 / 8 : ℝ) * Lam) :=
            mul_lt_mul_of_pos_left heta_lt (by norm_num)
        _ < 2 * Lam := by linarith
    have h4_gt : 2 * Lam < 4 * (((m : ℝ) + 1 + 2 * (3 / 4 : ℝ)) / ((m : ℝ) + 3)) * Lam := by
      have hf : (1 / 2 : ℝ) < ((m : ℝ) + 1 + 2 * (3 / 4 : ℝ)) / ((m : ℝ) + 3) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
      nlinarith
    have hm4_pos : 0 < (m : ℝ) / (4 * Lam) := by positivity
    dsimp [denom]; linarith
  have hdenMax_pos : 0 < denMax := by
    by_contra hnp
    have hle0 : denMax * Lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnp) hLam_nn
    linarith
  -- Combine into sharpenedChernConstantCurvCoeff m * m ≤ numer / (2 * denom):
  have hgap_ge :
      sharpenedChernConstantCurvCoeff m * (m : ℝ) ≤ numer / (2 * denom) := by
    unfold sharpenedChernConstantCurvCoeff
    change (min gzero gone / (2 * denMax)) * (m : ℝ) ≤ numer / (2 * denom)
    calc
      (min gzero gone / (2 * denMax)) * (m : ℝ)
        = (min gzero gone * ((m : ℝ) * Lam)) / (2 * denMax * Lam) := by
            field_simp [ne_of_gt hdenMax_pos, ne_of_gt hLam_pos]
      _ ≤ (min gzero gone * ((m : ℝ) * Lam)) / (2 * denom) := by
            refine div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ ≤ numer / (2 * denom) :=
            div_le_div_of_nonneg_right hnumer_ge (by linarith)
  unfold sharpenedThirdOrderThetaEigenvalueBound at hbase
  change (m : ℝ) / 2 + numer / (2 * denom) ≤ mdl.lamOne at hbase
  linarith

set_option maxHeartbeats 800000 in
/-- **Quantitative Resolution Milestone for Zhao's Constant-`|A|` Open Problem**:
For every dimension `m ≥ 2`:
1. `zhaoConstantCurvChernCoeff m < 211 / 5000 = 0.0422`,
2. `71 / 1000 < sharpenedChernConstantCurvCoeff m` (hence `sharpenedChernConstantCurvCoeff m > (5 / 3) * zhaoConstantCurvChernCoeff m` in every dimension `m ≥ 2`),
3. At the classical four-dimensional Chern conjecture dimension `m = 4`,
   `3 / 40 = 0.075 < sharpenedChernConstantCurvCoeff 4` (nearly doubling Zhao's `0.03827`). -/
theorem sharpenedChernConstantCurvCoeff_exceeds_threshold_and_zhao {m : ℕ} (hm : 2 ≤ m) :
    zhaoConstantCurvChernCoeff m < 211 / 5000 ∧
    (71 / 1000 : ℝ) < sharpenedChernConstantCurvCoeff m ∧
    (5 / 3 : ℝ) * zhaoConstantCurvChernCoeff m < sharpenedChernConstantCurvCoeff m ∧
    (3 / 40 : ℝ) < sharpenedChernConstantCurvCoeff 4 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  -- Part 1: zhaoConstantCurvChernCoeff m < 211 / 5000.
  have hzhao_lt : zhaoConstantCurvChernCoeff m < 211 / 5000 := by
    unfold zhaoConstantCurvChernCoeff
    have h1 : Real.sqrt ((m : ℝ) ^ 2 - 1) < (m : ℝ) := by
      calc
        Real.sqrt ((m : ℝ) ^ 2 - 1) < Real.sqrt ((m : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
        _ = (m : ℝ) := Real.sqrt_sq (le_of_lt hm_pos)
    have hpref_lt : Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * (m : ℝ)) < 1 / 48 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hs11_gt : (331 / 100 : ℝ) < Real.sqrt 11 := by
      have hsq : (331 / 100 : ℝ) ^ 2 < 11 := by norm_num
      calc
        (331 / 100 : ℝ) = Real.sqrt ((331 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) hsq
    have h10_lt : 10 / Real.sqrt 11 < 1000 / 331 := by
      have hs11_pos : (0 : ℝ) < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ hs11_pos (by norm_num)]
      linarith
    have hsmp_ge1 : 1 ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) :=
          Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr (by linarith))
    have hbr_lt : (10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) < 669 / 331 := by
      linarith
    rcases le_or_gt 0 ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) with hbr_nn | hbr_neg
    · have hprod :
          (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * (m : ℝ))) *
              ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) ≤
            (1 / 48 : ℝ) * (669 / 331 : ℝ) :=
        mul_le_mul (le_of_lt hpref_lt) (le_of_lt hbr_lt) hbr_nn (by norm_num)
      linarith [show (1 / 48 : ℝ) * (669 / 331 : ℝ) < 211 / 5000 by norm_num]
    · have hnp :
          (Real.sqrt ((m : ℝ) ^ 2 - 1) / (48 * (m : ℝ))) *
              ((10 / Real.sqrt 11) - Real.sqrt (((m : ℝ) + 1) / (m : ℝ))) < 0 :=
        mul_neg_of_pos_of_neg
          (div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by positivity)) hbr_neg
      linarith
  -- Helper: Pure-rational lower bound on sharpenedChernConstantCurvCoeff k for any k ≥ 2!
  have hrat_bound :
      ∀ {k : ℕ}, 2 ≤ k →
        let km := (k : ℝ)
        let sLb := (4 * km + 3) / (4 * km + 1)
        let rmLb := (8 * km - 7) / (8 * km - 3)
        let Lm := (99 / 80 : ℝ) + (21 / 100 : ℝ) / km
        let dm := (1 / 4 : ℝ) * ((km + 2) / km + (2 / 3 : ℝ) * ((km + 1) / (km * (km + 3))))
        let g0r := sLb * (30 / 31 : ℝ) - (1 / 4 : ℝ) * ((km + 1) / km)
        let g1r := sLb * Lm - (1 / 4 : ℝ) * ((km + 1) / km) - dm
        let ssUb := 90 / (30 + 15 * rmLb + 6 * rmLb ^ 2 + 2 * rmLb ^ 3)
        let denR := ssUb + (2 * (2 * km + 5)) / (km + 3) - g0r
        0 < denR ∧
        min (g0r / (2 * denR)) (g1r / (2 * denR)) ≤ sharpenedChernConstantCurvCoeff k := by
    intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    set km := (k : ℝ)
    set sLb := (4 * km + 3) / (4 * km + 1)
    set rmLb := (8 * km - 7) / (8 * km - 3)
    set Lm := (99 / 80 : ℝ) + (21 / 100 : ℝ) / km
    set dm := (1 / 4 : ℝ) * ((km + 2) / km + (2 / 3 : ℝ) * ((km + 1) / (km * (km + 3))))
    set g0r := sLb * (30 / 31 : ℝ) - (1 / 4 : ℝ) * ((km + 1) / km)
    set g1r := sLb * Lm - (1 / 4 : ℝ) * ((km + 1) / km) - dm
    set ssUb := 90 / (30 + 15 * rmLb + 6 * rmLb ^ 2 + 2 * rmLb ^ 3)
    set denR := ssUb + (2 * (2 * km + 5)) / (km + 3) - g0r
    -- 1. sLb ≤ √((km + 1) / km):
    have hsLb_le : sLb ≤ Real.sqrt ((km + 1) / km) := by
      have hsq : sLb ^ 2 ≤ (km + 1) / km := by
        dsimp [sLb]
        have hd : (km + 1) / km - ((4 * km + 3) / (4 * km + 1)) ^ 2 =
            1 / (km * (4 * km + 1) ^ 2) := by
          field_simp [ne_of_gt hk_pos, show 4 * km + 1 ≠ 0 by linarith]; ring
        have hpos : 0 ≤ 1 / (km * (4 * km + 1) ^ 2) := by positivity
        linarith
      calc
        sLb = Real.sqrt (sLb ^ 2) := (Real.sqrt_sq (by dsimp [sLb]; positivity)).symm
        _ ≤ Real.sqrt ((km + 1) / km) := Real.sqrt_le_sqrt hsq
    -- 2. rmLb ≤ √((km - 1) / km):
    have hrmLb_le : rmLb ≤ Real.sqrt ((km - 1) / km) := by
      have hsq : rmLb ^ 2 ≤ (km - 1) / km := by
        dsimp [rmLb]
        have hd : (km - 1) / km - ((8 * km - 7) / (8 * km - 3)) ^ 2 =
            (8 * km - 9) / (km * (8 * km - 3) ^ 2) := by
          have hk_ne : km ≠ 0 := ne_of_gt hk_pos
          have h8_ne : 8 * km - 3 ≠ 0 := by linarith
          rw [div_pow, div_sub_div _ _ hk_ne (pow_ne_zero 2 h8_ne)]
          congr 1; ring
        have hpos : 0 ≤ (8 * km - 9) / (km * (8 * km - 3) ^ 2) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      calc
        rmLb = Real.sqrt (rmLb ^ 2) :=
          (Real.sqrt_sq (by dsimp [rmLb]; exact div_nonneg (by linarith) (by linarith))).symm
        _ ≤ Real.sqrt ((km - 1) / km) := Real.sqrt_le_sqrt hsq
    have hrmLb_nn : 0 ≤ rmLb := by dsimp [rmLb]; exact div_nonneg (by linarith) (by linarith)
    have hss_le : sharpTelescopingSlope k ≤ ssUb := by
      unfold sharpTelescopingSlope
      dsimp [ssUb, km]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h2 : rmLb ^ 2 ≤ (Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) ^ 2 := by nlinarith
      have h3 : rmLb ^ 3 ≤ (Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) ^ 3 := by
        calc
          rmLb ^ 3 = rmLb ^ 2 * rmLb := by ring
          _ ≤ (Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) ^ 2 *
                Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) :=
              mul_le_mul h2 hrmLb_le hrmLb_nn (sq_nonneg _)
          _ = _ := by ring
      linarith
    -- 3. 30 / 31 ≤ √bm and Lm ≤ √(am + bm):
    set am := (39 * km + 25) / (64 * km)
    set bm := 1 - quarticCurvVarianceFactor k / 16
    have hq_nn_k : 0 ≤ quarticCurvVarianceFactor k := (quarticCurvVarianceFactor_bounds hk).1
    have hq_lt1 : quarticCurvVarianceFactor k < 1 := (quarticCurvVarianceFactor_bounds hk).2
    have hbm_ge : (15 / 16 : ℝ) ≤ bm := by dsimp [bm]; linarith
    have h30_le : (30 / 31 : ℝ) ≤ Real.sqrt bm := by
      calc
        (30 / 31 : ℝ) = Real.sqrt ((30 / 31 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt bm := Real.sqrt_le_sqrt (by linarith [show (30 / 31 : ℝ) ^ 2 ≤ 15 / 16 by norm_num])
    have hLm_le : Lm ≤ Real.sqrt (am + bm) := by
      have hsq : Lm ^ 2 ≤ am + bm := by
        set k2 := km - 2
        have hk2_nn : 0 ≤ k2 := by dsimp [k2]; linarith
        have hk_eq : km = k2 + 2 := by dsimp [k2]; ring
        have hid :
            (am + bm) - Lm ^ 2 =
              (2475 * k2 ^ 3 + 21715 * k2 ^ 2 + 30764 * k2 + 1524) /
                (160000 * (k2 + 2) ^ 2 * (k2 + 1)) := by
          dsimp [am, bm, Lm, quarticCurvVarianceFactor, km]
          have hk_eq2 : (k : ℝ) = k2 + 2 := hk_eq
          rw [hk_eq2]
          have h1 : k2 + 2 ≠ 0 := by linarith
          have h2 : k2 + 2 - 1 ≠ 0 := by linarith
          have h3 : k2 + 1 ≠ 0 := by linarith
          field_simp [h1, h2, h3]
          ring
        have hpos :
            0 ≤ (2475 * k2 ^ 3 + 21715 * k2 ^ 2 + 30764 * k2 + 1524) /
              (160000 * (k2 + 2) ^ 2 * (k2 + 1)) := by positivity
        linarith
      calc
        Lm = Real.sqrt (Lm ^ 2) := (Real.sqrt_sq (by dsimp [Lm]; positivity)).symm
        _ ≤ Real.sqrt (am + bm) := Real.sqrt_le_sqrt hsq
    set smp := Real.sqrt ((km + 1) / km)
    have hsmp_sq : smp ^ 2 = (km + 1) / km := Real.sq_sqrt (by positivity)
    set gzero := smp * (Real.sqrt bm - (1 / 4 : ℝ) * smp)
    set gone := smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp) - dm
    have hg0_ge : g0r ≤ gzero := by
      have hrw : gzero = smp * Real.sqrt bm - (1 / 4 : ℝ) * ((km + 1) / km) := by
        dsimp [gzero]; rw [← hsmp_sq]; ring
      rw [hrw]; dsimp [g0r]
      have hm1 := mul_le_mul hsLb_le h30_le (by norm_num) (Real.sqrt_nonneg _)
      linarith
    have hg1_ge : g1r ≤ gone := by
      have hrw : gone = smp * Real.sqrt (am + bm) - (1 / 4 : ℝ) * ((km + 1) / km) - dm := by
        dsimp [gone]; rw [← hsmp_sq]; ring
      rw [hrw]; dsimp [g1r]
      have hm1 := mul_le_mul hsLb_le hLm_le (by dsimp [Lm]; positivity) (Real.sqrt_nonneg _)
      linarith
    -- 4. max (-gzero) ((1 / 4) - smp * (√(am + bm) - (1 / 4) * smp)) ≤ -g0r!
    have hmax_le :
        max (-gzero) ((1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp)) ≤ -g0r := by
      refine max_le (by linarith) ?_
      have hrw : (1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp) =
          (1 / 4 : ℝ) - (smp * Real.sqrt (am + bm) - (1 / 4 : ℝ) * ((km + 1) / km)) := by
        rw [← hsmp_sq]; ring
      rw [hrw]
      have hm1 := mul_le_mul hsLb_le hLm_le (by dsimp [Lm]; positivity) (Real.sqrt_nonneg _)
      -- Show (1 / 4) - sLb * Lm ≤ -sLb * (30 / 31), i.e. 1 / 4 ≤ sLb * (Lm - 30 / 31):
      have hsLb_ge1 : 1 ≤ sLb := by
        dsimp [sLb]; rw [one_le_div (by linarith)]; linarith
      have hLm_diff : (1 / 4 : ℝ) ≤ Lm - (30 / 31 : ℝ) := by
        have h99 : (99 / 80 : ℝ) - (30 / 31 : ℝ) ≥ 1 / 4 := by norm_num
        have h21 : 0 ≤ (21 / 100 : ℝ) / km := by positivity
        dsimp [Lm]; linarith
      have hprod : (1 / 4 : ℝ) ≤ sLb * (Lm - (30 / 31 : ℝ)) := by
        calc
          (1 / 4 : ℝ) = 1 * (1 / 4 : ℝ) := (one_mul _).symm
          _ ≤ sLb * (Lm - (30 / 31 : ℝ)) := mul_le_mul hsLb_ge1 hLm_diff (by norm_num) (by linarith)
      dsimp [g0r]; linarith
    -- 5. Positivity of g0r, g1r, and denR:
    have hg0r_pos : 0 < g0r := by
      dsimp [g0r, sLb]
      have hid0 :
          ((4 * km + 3) / (4 * km + 1)) * (30 / 31 : ℝ) - (1 / 4 : ℝ) * ((km + 1) / km) =
            (356 * km ^ 2 + 205 * km - 31) / (124 * km * (4 * km + 1)) := by
        have hk_ne : km ≠ 0 := ne_of_gt hk_pos
        have h4_ne : 4 * km + 1 ≠ 0 := by linarith
        field_simp [hk_ne, h4_ne]; ring
      rw [hid0]
      exact div_pos (by nlinarith) (by positivity)
    have hg1r_pos : 0 < g1r := by
      have hsLb_ge1 : 1 ≤ sLb := by dsimp [sLb]; rw [one_le_div (by linarith)]; linarith
      have hLm_ge : (99 / 80 : ℝ) ≤ Lm := by
        dsimp [Lm]
        have h21 : 0 ≤ (21 / 100 : ℝ) / km := by positivity
        linarith
      have hprod1 : (99 / 80 : ℝ) ≤ sLb * Lm := by
        calc
          (99 / 80 : ℝ) = 1 * (99 / 80 : ℝ) := (one_mul _).symm
          _ ≤ sLb * Lm := mul_le_mul hsLb_ge1 hLm_ge (by norm_num) (by linarith)
      have h14_le : (1 / 4 : ℝ) * ((km + 1) / km) ≤ 3 / 8 := by
        have : (km + 1) / km ≤ 3 / 2 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
        linarith
      have hdm_le : dm ≤ 11 / 20 := by
        dsimp [dm]
        have h1 : (km + 2) / km ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
        have h2 : (km + 1) / (km * (km + 3)) ≤ 3 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      dsimp [g1r]; linarith
    set denMax :=
      sharpTelescopingSlope k + (2 * (2 * km + 5)) / (km + 3) +
        max (-gzero) ((1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp))
    have hdenMax_le_denR : denMax ≤ denR := by dsimp [denMax, denR]; linarith
    have hdenMax_pos : 0 < denMax := by
      have hss_pos : 0 < sharpTelescopingSlope k := by
        unfold sharpTelescopingSlope; positivity
      have hgzero_lt : gzero < 2 := by
        have hsmp_lt : smp < 5 / 4 := by
          have hf : (km + 1) / km < (5 / 4 : ℝ) ^ 2 := by rw [div_lt_iff₀ hk_pos]; linarith
          calc
            smp < Real.sqrt ((5 / 4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hf
            _ = 5 / 4 := Real.sqrt_sq (by norm_num)
        have hbm_le1 : bm ≤ 1 := by
          dsimp [bm]; linarith [div_nonneg hq_nn_k (by norm_num : (0 : ℝ) ≤ 16)]
        have hsbm_le1 : Real.sqrt bm ≤ 1 := by
          calc
            Real.sqrt bm ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hbm_le1
            _ = 1 := Real.sqrt_one
        dsimp [gzero]
        nlinarith [Real.sqrt_nonneg ((km + 1) / km)]
      have h2_gt : 2 < (2 * (2 * km + 5)) / (km + 3) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have hmax_ge : -gzero ≤ max (-gzero) ((1 / 4 : ℝ) - smp * (Real.sqrt (am + bm) - (1 / 4 : ℝ) * smp)) :=
        le_max_left _ _
      dsimp [denMax]; linarith
    have hdenR_pos : 0 < denR := lt_of_lt_of_le hdenMax_pos hdenMax_le_denR
    refine ⟨hdenR_pos, ?_⟩
    unfold sharpenedChernConstantCurvCoeff
    change min (g0r / (2 * denR)) (g1r / (2 * denR)) ≤ min gzero gone / (2 * denMax)
    have hmin_num : min g0r g1r ≤ min gzero gone := min_le_min hg0_ge hg1_ge
    have hmin_div :
        min (g0r / (2 * denR)) (g1r / (2 * denR)) = min g0r g1r / (2 * denR) := by
      rcases le_total g0r g1r with hle | hle
      · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle (by linarith))]
      · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle (by linarith))]
    rw [hmin_div]
    have hmnn : 0 ≤ min g0r g1r := le_of_lt (lt_min hg0r_pos hg1r_pos)
    calc
      min g0r g1r / (2 * denR) ≤ min g0r g1r / (2 * denMax) :=
        div_le_div_of_nonneg_left hmnn (by linarith) (by linarith)
      _ ≤ min gzero gone / (2 * denMax) :=
        div_le_div_of_nonneg_right hmin_num (by linarith)
  -- Part 2: Apply hrat_bound at m ≥ 2 and use the positive-coefficient degree-6 polynomials!
  have h71 : (71 / 1000 : ℝ) < sharpenedChernConstantCurvCoeff m := by
    obtain ⟨hdenR_pos, hle_m⟩ := hrat_bound hm
    set m2 := (m : ℝ) - 2
    have hm2_nn : 0 ≤ m2 := by dsimp [m2]; linarith
    set km := (m : ℝ)
    have hkm_eq : km = m2 + 2 := by dsimp [km, m2]; ring
    set sLb := (4 * km + 3) / (4 * km + 1)
    set rmLb := (8 * km - 7) / (8 * km - 3)
    set Lm := (99 / 80 : ℝ) + (21 / 100 : ℝ) / km
    set dm := (1 / 4 : ℝ) * ((km + 2) / km + (2 / 3 : ℝ) * ((km + 1) / (km * (km + 3))))
    set g0r := sLb * (30 / 31 : ℝ) - (1 / 4 : ℝ) * ((km + 1) / km)
    set g1r := sLb * Lm - (1 / 4 : ℝ) * ((km + 1) / km) - dm
    set ssUb := 90 / (30 + 15 * rmLb + 6 * rmLb ^ 2 + 2 * rmLb ^ 3)
    set denR := ssUb + (2 * (2 * km + 5)) / (km + 3) - g0r
    have hss_flat :
        ssUb = (46080 * m2 ^ 3 + 224640 * m2 ^ 2 + 365040 * m2 + 197730) /
          (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501) := by
      dsimp [ssUb, rmLb]
      rw [hkm_eq]
      have h8 : 8 * (m2 + 2) - 3 ≠ 0 := by linarith
      have hden_inner :
          30 + 15 * ((8 * (m2 + 2) - 7) / (8 * (m2 + 2) - 3)) +
            6 * ((8 * (m2 + 2) - 7) / (8 * (m2 + 2) - 3)) ^ 2 +
            2 * ((8 * (m2 + 2) - 7) / (8 * (m2 + 2) - 3)) ^ 3 =
          (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501) / (8 * (m2 + 2) - 3) ^ 3 := by
        field_simp [h8]; ring
      rw [hden_inner, div_div_eq_mul_div]
      congr 1; ring
    have hQ_ne : 27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501 ≠ 0 := by positivity
    have h1 : 4 * (m2 + 2) + 1 ≠ 0 := by linarith
    have h3 : m2 + 2 ≠ 0 := by linarith
    have h4 : m2 + 2 + 3 ≠ 0 := by linarith
    refine lt_of_lt_of_le (lt_min ?_ ?_) hle_m
    · change (71 / 1000 : ℝ) < g0r / (2 * denR)
      rw [lt_div_iff₀ (mul_pos two_pos hdenR_pos)]
      have hid0 :
          g0r - (71 / 1000 : ℝ) * (2 * denR) =
            (70858752 * m2 ^ 6 + 4182246144 * m2 ^ 5 + 36235464672 * m2 ^ 4 +
              128506329348 * m2 ^ 3 + 224408236527 * m2 ^ 2 + 192339739548 * m2 +
              64803110769) /
            (62000 * (m2 + 2) * (m2 + 2 + 3) * (4 * (m2 + 2) + 1) *
              (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501)) := by
        dsimp [denR]
        rw [hss_flat]
        dsimp [g0r, sLb]
        rw [hkm_eq]
        field_simp [h1, h3, h4, hQ_ne]
        ring
      have hpos0 :
          0 < (70858752 * m2 ^ 6 + 4182246144 * m2 ^ 5 + 36235464672 * m2 ^ 4 +
              128506329348 * m2 ^ 3 + 224408236527 * m2 ^ 2 + 192339739548 * m2 +
              64803110769) /
            (62000 * (m2 + 2) * (m2 + 2 + 3) * (4 * (m2 + 2) + 1) *
              (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501)) := by
        positivity
      linarith
    · change (71 / 1000 : ℝ) < g1r / (2 * denR)
      rw [lt_div_iff₀ (mul_pos two_pos hdenR_pos)]
      have hid1 :
          g1r - (71 / 1000 : ℝ) * (2 * denR) =
            (611475456 * m2 ^ 6 + 11560374272 * m2 ^ 5 + 70015915776 * m2 ^ 4 +
              194813384064 * m2 ^ 3 + 272931759726 * m2 ^ 2 + 184068296379 * m2 +
              45850867857) /
            (186000 * (m2 + 2) * (m2 + 2 + 3) * (4 * (m2 + 2) + 1) *
              (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501)) := by
        dsimp [denR]
        rw [hss_flat]
        dsimp [g0r, g1r, dm, Lm, sLb]
        rw [hkm_eq]
        field_simp [h1, h3, h4, hQ_ne]
        ring
      have hpos1 :
          0 < (611475456 * m2 ^ 6 + 11560374272 * m2 ^ 5 + 70015915776 * m2 ^ 4 +
              194813384064 * m2 ^ 3 + 272931759726 * m2 ^ 2 + 184068296379 * m2 +
              45850867857) /
            (186000 * (m2 + 2) * (m2 + 2 + 3) * (4 * (m2 + 2) + 1) *
              (27136 * m2 ^ 3 + 123840 * m2 ^ 2 + 189048 * m2 + 96501)) := by
        positivity
      linarith
  -- Part 3: At m = 4, 3 / 40 = 0.075 < sharpenedChernConstantCurvCoeff 4!
  have hm4_gt : (3 / 40 : ℝ) < sharpenedChernConstantCurvCoeff 4 := by
    obtain ⟨_, hle4⟩ := hrat_bound (by norm_num : 2 ≤ 4)
    refine lt_of_lt_of_le ?_ hle4
    norm_num
  refine ⟨hzhao_lt, h71, ?_, hm4_gt⟩
  linarith

/-! ### Sharpened Constant-`|A|` Dirichlet-to-Neumann / Steklov Energy & Volume Bound -/

/-- Sharpened constant-`|A|` Dirichlet-energy constant `E_{new}(m)` (`ε = (1 / 3) √(m / (m - 1)) / |A|`,
`θ = 1 / 2`):
`2 * (m * (sharpTelescopingSlope m + 3 * √((m - 1) / m) * ((m + 2) / (m + 3)))
       + (2 / 3) * √(m / (m - 1)) * (((m + 1) * (m + 4)) / (m + 3)))
 / (1 - (2 * m² - 4 * m + 3) / (9 * (m - 1)²))`. -/
noncomputable def sharpenedConstantCurvEnergyConst (m : ℕ) : ℝ :=
  (2 * ((m : ℝ) *
      (sharpTelescopingSlope m +
        3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
    (2 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) *
      ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) /
  (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2))

/-- Y. Zhao's constant-`|A|` Dirichlet-energy constant `E(m)` (`arXiv:2603.20890v1`, Lemma 5.1 &
Theorem 1.4):
`(9 √(m (m - 1)) + (8 (m + 1) √m) / (5 √(m - 1))) / (1 - 4 (2 m² - 3 m + 2) / (25 (m - 1)²))`. -/
noncomputable def zhaoConstantCurvEnergyConst (m : ℕ) : ℝ :=
  (9 * Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) +
    (8 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ)) / (5 * Real.sqrt ((m : ℝ) - 1))) /
  (1 - (4 * (2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2)) / (25 * ((m : ℝ) - 1) ^ 2))

set_option maxHeartbeats 800000 in
/-- **Conditional Sharpened Constant-`|A|` Dirichlet-Energy and Steklov Volume Bound**:
In any `TwoDomainThirdOrderMinimalModel m Sigma` with constant `|A| = Λ ≥ √m`
(`∀ p, vecNormSq (mdl.mu p) = Λ²`) and `0 < ∫_Σ f²`,
`E_{dir} / ∫_Σ f² ≤ sharpenedConstantCurvEnergyConst m / |A|`.
Combined with any Steklov lower bound `τ₁ ≤ E_{dir} / ∫_Σ f²` (such as Fraser-Schoen / Zhao
Theorem 5.2 `τ₁ ≥ Vol(S^m) / (D(m) Vol(Σ))`), this immediately implies
`|A| ≤ (sharpenedConstantCurvEnergyConst m / τ₁)`. -/
theorem thirdOrder_constantCurvature_steklov_energy_and_volume_bound {m : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma)
    (hconst_pt : ∀ p : Sigma, vecNormSq (mdl.mu p) = mdl.curvMax ^ 2)
    (hf_pos : 0 < mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2)) :
    mdl.dirichletEnergy /
        mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2) ≤
      sharpenedConstantCurvEnergyConst m / mdl.curvMax ∧
    (∀ {tauSteklov : ℝ}, 0 < tauSteklov →
      tauSteklov ≤ mdl.dirichletEnergy /
          mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2) →
      mdl.curvMax ≤ sharpenedConstantCurvEnergyConst m / tauSteklov) := by
  have hm : 2 ≤ m := mdl.hDim
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set Lam := mdl.curvMax
  have hLam_nn : 0 ≤ Lam := le_trans mdl.hCurvMinNonneg mdl.hCurvMinLeMax
  have hLam_pos : 0 < Lam := by nlinarith [mdl.hSimons]
  set eps := ((1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))) / Lam
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps2L2 : eps ^ 2 * Lam ^ 2 = ((m : ℝ) / (9 * ((m : ℝ) - 1))) := by
    dsimp [eps]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hLam_pos, ne_of_gt hm1_pos]
    ring
  have hgrad_nn : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2 ≤ 1 := by
    have h1 : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2 =
        (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * (eps ^ 2 * Lam ^ 2) := by ring
    rw [h1, heps2L2]
    have h2 : (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * ((m : ℝ) / (9 * ((m : ℝ) - 1))) = 25 / 36 := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]; ring
    linarith
  have hboch := thirdOrder_upgraded_bochner_lemma mdl heps_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hgrad_nn
  -- Pointwise completing the square at |A|² = Lam²:
  -- 2 * ((m+1)/m) * lamOne^2 * f^2 - 2 * eps * ((m+1)/m) * lamOne * Lam^2 * |f * nu|
  --   + ((m+1)/(2*m)) * eps^2 * Lam^4 * nu^2 ≥ 0!
  set cden := 1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2)
  have hcden_pos : 0 < cden := by
    dsimp [cden]
    set m2 := (m : ℝ) - 2
    have hm2_nn : 0 ≤ m2 := by dsimp [m2]; linarith
    have hid :
        1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2) =
          (7 * m2 ^ 2 + 14 * m2 + 6) / (9 * (m2 + 1) ^ 2) := by
      have hm_eq : (m : ℝ) = m2 + 2 := by dsimp [m2]; ring
      rw [hm_eq]
      field_simp [show m2 + 2 - 1 ≠ 0 by linarith, show m2 + 1 ≠ 0 by linarith]
      ring
    rw [hid]; positivity
  have hpt_sq :
      ∀ p : Sigma,
        ((1 / 2 : ℝ) * cden * Lam ^ 2) * (mdl.normalJump p) ^ 2 ≤
          (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 +
            (mdl.lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) +
              ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * vecNormSq (mdl.mu p)) *
                vecNormSq (mdl.mu p)) * (mdl.normalJump p) ^ 2 -
            2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * vecNormSq (mdl.mu p) *
              |mdl.eigenfun p * mdl.normalJump p| := by
    intro p
    rw [hconst_pt p, abs_mul]
    have hsq_comp :
        0 ≤ (2 * (((m : ℝ) + 1) / (m : ℝ))) *
          (mdl.lamOne * |mdl.eigenfun p| - (1 / 2 : ℝ) * eps * Lam ^ 2 * |mdl.normalJump p|) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexp_sq :
        (2 * (((m : ℝ) + 1) / (m : ℝ))) *
            (mdl.lamOne * |mdl.eigenfun p| - (1 / 2 : ℝ) * eps * Lam ^ 2 * |mdl.normalJump p|) ^ 2 =
          (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * (mdl.eigenfun p) ^ 2 -
            2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * Lam ^ 2 *
              (|mdl.eigenfun p| * |mdl.normalJump p|) +
            ((((m : ℝ) + 1) / (2 * (m : ℝ))) * (eps ^ 2 * Lam ^ 2) * Lam ^ 2) *
              (mdl.normalJump p) ^ 2 := by
      have hring :
          (2 * (((m : ℝ) + 1) / (m : ℝ))) *
              (mdl.lamOne * |mdl.eigenfun p| - (1 / 2 : ℝ) * eps * Lam ^ 2 * |mdl.normalJump p|) ^ 2 =
            (2 * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne ^ 2) * |mdl.eigenfun p| ^ 2 -
              2 * eps * (((m : ℝ) + 1) / (m : ℝ)) * mdl.lamOne * Lam ^ 2 *
                (|mdl.eigenfun p| * |mdl.normalJump p|) +
              ((((m : ℝ) + 1) / (2 * (m : ℝ))) * (eps ^ 2 * Lam ^ 2) * Lam ^ 2) *
                |mdl.normalJump p| ^ 2 := by ring
      rw [hring, sq_abs, sq_abs]
    have hgrad_drop :
        0 ≤ mdl.lamOne * (1 - (25 / 4 : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 * eps ^ 2) *
            (mdl.normalJump p) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith [mdl.hChoiWang]) (sub_nonneg.mpr hgrad_nn)) (sq_nonneg _)
    have hcoeff_id :
        ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * (eps ^ 2 * Lam ^ 2)) -
            (((m : ℝ) + 1) / (2 * (m : ℝ))) * (eps ^ 2 * Lam ^ 2) =
          (1 / 2 : ℝ) * cden := by
      rw [heps2L2]
      dsimp [cden, quarticCurvVarianceFactor]
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      ring
    have hrew_q :
        ((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * eps ^ 2 * Lam ^ 2) * Lam ^ 2 =
          (((1 / 2 : ℝ) - (quarticCurvVarianceFactor m / 2) * (eps ^ 2 * Lam ^ 2)) -
              (((m : ℝ) + 1) / (2 * (m : ℝ))) * (eps ^ 2 * Lam ^ 2)) * Lam ^ 2 +
            ((((m : ℝ) + 1) / (2 * (m : ℝ))) * (eps ^ 2 * Lam ^ 2) * Lam ^ 2) := by
      ring
    rw [hcoeff_id] at hrew_q
    nlinarith [hsq_comp, hexp_sq, hgrad_drop, hrew_q, sq_nonneg (mdl.normalJump p)]
  have hnu2_cont : Continuous (fun p => (mdl.normalJump p) ^ 2) :=
    mdl.hNormalJumpCont.pow 2
  have hnu2_scaled : Continuous (fun p =>
      ((1 / 2 : ℝ) * cden * Lam ^ 2) * (mdl.normalJump p) ^ 2) :=
    continuous_const.mul hnu2_cont
  have hint_sq := mdl.surf.mono hnu2_scaled
    (mdl.cont_upgradedBoundaryIntegrand eps) hpt_sq
  rw [mdl.surf.map_const_mul _ _ hnu2_cont] at hint_sq
  -- Bound the RHS of hboch using 2 * lamOne - m ≤ m, lamOne ≤ m, and m ≤ Lam²:
  have hrhs_le :
      ((2 * mdl.lamOne - (m : ℝ)) *
          (telescopingTubeTraceConst m Lam +
            (((m : ℝ) + 1 + 2 * (1 / 2 : ℝ)) / ((m : ℝ) + 3)) / eps) +
        2 * eps *
          (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
            (1 / (1 / 2 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))) ≤
      ((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam := by
    have htele := telescopingTubeTraceConst_le_sharpTelescopingSlope hm hLam_nn mdl.hSimons
    have h2lam_le : 2 * mdl.lamOne - (m : ℝ) ≤ (m : ℝ) := by linarith [mdl.hTakahashi]
    have h2lam_nn : 0 ≤ 2 * mdl.lamOne - (m : ℝ) := by linarith [mdl.hChoiWang]
    have hinv_eps :
        1 / eps = 3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Lam := by
      dsimp [eps]
      have hprod :
          Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hc : ((m : ℝ) / ((m : ℝ) - 1)) * (((m : ℝ) - 1) / (m : ℝ)) = 1 := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
        rw [hc, Real.sqrt_one]
      rw [div_eq_iff (ne_of_gt heps_pos)]
      dsimp [eps]
      calc
        (1 : ℝ) = (Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) *
              (Lam / Lam) := by rw [hprod, div_self (ne_of_gt hLam_pos), mul_one]
        _ = (3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Lam) *
              ((1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) / Lam) := by ring
    have hterm1 :
        (2 * mdl.lamOne - (m : ℝ)) *
            (telescopingTubeTraceConst m Lam +
              (((m : ℝ) + 1 + 2 * (1 / 2 : ℝ)) / ((m : ℝ) + 3)) / eps) ≤
          (m : ℝ) *
            (sharpTelescopingSlope m +
              3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) * Lam := by
      have hb_le :
          telescopingTubeTraceConst m Lam +
              (((m : ℝ) + 1 + 2 * (1 / 2 : ℝ)) / ((m : ℝ) + 3)) / eps ≤
            (sharpTelescopingSlope m +
              3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) * Lam := by
        have h1 : (((m : ℝ) + 1 + 2 * (1 / 2 : ℝ)) / ((m : ℝ) + 3)) / eps =
            (((m : ℝ) + 2) / ((m : ℝ) + 3)) * (1 / eps) := by ring
        rw [h1, hinv_eps]
        linarith
      calc
        (2 * mdl.lamOne - (m : ℝ)) *
            (telescopingTubeTraceConst m Lam +
              (((m : ℝ) + 1 + 2 * (1 / 2 : ℝ)) / ((m : ℝ) + 3)) / eps)
          ≤ (m : ℝ) *
              ((sharpTelescopingSlope m +
                3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) * Lam) :=
            mul_le_mul h2lam_le hb_le
              (add_nonneg
                (le_of_lt (telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam_nn mdl.hSimons).1)
                (by positivity))
              (le_of_lt hm_pos)
        _ = _ := by ring
    have hquad_le :
        2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) ≤
          (m : ℝ) ^ 2 + (m : ℝ) := by
      have hd :
          ((m : ℝ) ^ 2 + (m : ℝ)) -
              (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ)) =
            2 * mdl.lamOne * ((m : ℝ) - mdl.lamOne) := by ring
      have hnn : 0 ≤ 2 * mdl.lamOne * ((m : ℝ) - mdl.lamOne) :=
        mul_nonneg (by linarith [mdl.hChoiWang]) (by linarith [mdl.hTakahashi])
      linarith
    have hterm2 :
        2 * eps *
            (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
              (1 / (1 / 2 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))) ≤
          ((2 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) *
            ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))) * Lam := by
      have hsum_alg :
          (m : ℝ) ^ 2 + (m : ℝ) +
              (1 / (1 / 2 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)) =
            (m : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)) := by
        field_simp [show (m : ℝ) + 3 ≠ 0 by linarith]; ring
      have hm_div_Lam : (m : ℝ) / Lam ≤ Lam :=
        (div_le_iff₀ hLam_pos).mpr (by linarith [mdl.hSimons, sq Lam])
      calc
        2 * eps *
            (2 * mdl.lamOne ^ 2 - 2 * (m : ℝ) * mdl.lamOne + (m : ℝ) ^ 2 + (m : ℝ) +
              (1 / (1 / 2 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3)))
          ≤ 2 * eps *
              ((m : ℝ) ^ 2 + (m : ℝ) +
                (1 / (1 / 2 : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 3))) :=
            mul_le_mul_of_nonneg_left (by linarith [hquad_le]) (by positivity)
        _ = ((2 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) *
              ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))) * ((m : ℝ) / Lam) := by
            rw [hsum_alg]; dsimp [eps]; ring
        _ ≤ ((2 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) *
              ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))) * Lam :=
            mul_le_mul_of_nonneg_left hm_div_Lam (by positivity)
    have hE_eq :
        ((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam =
          ((m : ℝ) *
              (sharpTelescopingSlope m +
                3 * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) *
              ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))) * Lam := by
      unfold sharpenedConstantCurvEnergyConst
      change ((1 / 2 : ℝ) * cden * ((2 * _) / cden)) * Lam = _
      field_simp [ne_of_gt hcden_pos]
    rw [hE_eq]
    linarith
  -- Apply Cauchy-Schwarz: E_{dir}² ≤ (∫ f²) * (∫ ν²)!
  set If2 := mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2)
  set Inu2 := mdl.surf.eval (fun p => (mdl.normalJump p) ^ 2) (mdl.hNormalJumpCont.pow 2)
  set Edir := mdl.dirichletEnergy
  have hcs : Edir ^ 2 ≤ If2 * Inu2 := by
    dsimp [Edir, If2, Inu2]
    rw [mdl.hGreenFlux]
    exact mdl.surf.cauchy_schwarz mdl.eigenfun mdl.normalJump
      mdl.hEigenfunCont mdl.hNormalJumpCont
  have hcomb1 :
      ((1 / 2 : ℝ) * cden * Lam ^ 2) * Inu2 ≤
        (((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam) * Edir :=
    le_trans hint_sq (le_trans hboch (mul_le_mul_of_nonneg_right hrhs_le (le_of_lt mdl.hDirichletPos)))
  have hdir2_le :
      (((1 / 2 : ℝ) * cden * Lam ^ 2) * Edir) * Edir ≤
        ((((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam) * If2) * Edir := by
    calc
      (((1 / 2 : ℝ) * cden * Lam ^ 2) * Edir) * Edir
        = ((1 / 2 : ℝ) * cden * Lam ^ 2) * Edir ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * cden * Lam ^ 2) * (If2 * Inu2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = If2 * (((1 / 2 : ℝ) * cden * Lam ^ 2) * Inu2) := by ring
      _ ≤ If2 * ((((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam) * Edir) :=
          mul_le_mul_of_nonneg_left hcomb1 (le_of_lt hf_pos)
      _ = ((((1 / 2 : ℝ) * cden * sharpenedConstantCurvEnergyConst m) * Lam) * If2) * Edir := by ring
  have hcancel_dir :
      ((1 / 2 : ℝ) * cden * Lam) * (Lam * Edir) ≤
        ((1 / 2 : ℝ) * cden * Lam) * (sharpenedConstantCurvEnergyConst m * If2) := by
    have h1 := le_of_mul_le_mul_right hdir2_le mdl.hDirichletPos
    linarith
  have hLam_dir := le_of_mul_le_mul_left hcancel_dir (by positivity : 0 < (1 / 2 : ℝ) * cden * Lam)
  have hmain_ratio :
      mdl.dirichletEnergy /
          mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2) ≤
        sharpenedConstantCurvEnergyConst m / Lam := by
    rw [div_le_div_iff₀ hf_pos hLam_pos]
    linarith
  refine ⟨hmain_ratio, ?_⟩
  intro tauSteklov htau_pos htau_le
  have hlt := le_trans htau_le hmain_ratio
  rw [le_div_iff₀ hLam_pos] at hlt
  rw [le_div_iff₀ htau_pos]
  linarith

/-- **Universal Strict Improvement Over Zhao's Constant-`|A|` Energy & Volume Constant**
(`arXiv:2603.20890v1`, Lemma 5.1 & Theorem 1.4):
For every dimension `m ≥ 2`,
`0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m`. -/
theorem sharpenedConstantCurvEnergyConst_lt_zhaoConstantCurvEnergyConst {m : ℕ} (hm : 2 ≤ m) :
    0 < sharpenedConstantCurvEnergyConst m ∧
    sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set m2 := (m : ℝ) - 2
  have hm2_nn : 0 ≤ m2 := by dsimp [m2]; linarith
  have hm_eq : (m : ℝ) = m2 + 2 := by dsimp [m2]; ring
  set sRatio := Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))
  have hsRatio_pos : 0 < sRatio := Real.sqrt_pos.mpr (by positivity)
  have hden_new_pos : 0 < 1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2) := by
    have hid :
        1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2) =
          (7 * m2 ^ 2 + 14 * m2 + 6) / (9 * (m2 + 1) ^ 2) := by
      rw [hm_eq]; field_simp [show m2 + 2 - 1 ≠ 0 by linarith, show m2 + 1 ≠ 0 by linarith]; ring
    rw [hid]; positivity
  have hpos_new : 0 < sharpenedConstantCurvEnergyConst m := by
    unfold sharpenedConstantCurvEnergyConst
    refine div_pos ?_ hden_new_pos
    have hss_pos : 0 < sharpTelescopingSlope m := by unfold sharpTelescopingSlope; positivity
    positivity
  -- Upper bound sharpTelescopingSlope m < (90 / 53) * sRatio via sharpTelescopingSlope_lt_zhaoTubeTraceConst:
  have hss_lt : sharpTelescopingSlope m < (90 / 53 : ℝ) * sRatio := by
    have h1 := sharpTelescopingSlope_lt_zhaoTubeTraceConst hm (by norm_num : (0 : ℝ) < 1)
    unfold zhaoTubeTraceConst at h1
    dsimp [sRatio]
    linarith
  have hinv_s : Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) = (((m : ℝ) - 1) / (m : ℝ)) * sRatio := by
    dsimp [sRatio]
    have h1 : ((m : ℝ) - 1) / (m : ℝ) = (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have hprod :
        Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hc : (((m : ℝ) - 1) / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) - 1)) = 1 := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      rw [hc, Real.sqrt_one]
    calc
      Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
        = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * 1 := (mul_one _).symm
      _ = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) *
            (Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))) := by
            rw [hprod]
      _ = (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by
            ring
      _ = (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by rw [← h1]
  -- Express zhaoConstantCurvEnergyConst m = sRatio * Ezhao_rat:
  have hzhao_eq :
      zhaoConstantCurvEnergyConst m =
        sRatio *
          ((9 * ((m : ℝ) - 1) + (8 / 5 : ℝ) * ((m : ℝ) + 1)) /
            (1 - (4 * (2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2)) / (25 * ((m : ℝ) - 1) ^ 2))) := by
    unfold zhaoConstantCurvEnergyConst
    dsimp [sRatio]
    have h1 : Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) =
        ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by
      calc
        Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
          = Real.sqrt (((m : ℝ) - 1) ^ 2 * ((m : ℝ) / ((m : ℝ) - 1))) := by
              congr 1; field_simp [ne_of_gt hm1_pos]
        _ = Real.sqrt (((m : ℝ) - 1) ^ 2) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) :=
              Real.sqrt_mul (sq_nonneg _) _
        _ = ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) := by
              rw [Real.sqrt_sq (le_of_lt hm1_pos)]
    have h2 : Real.sqrt (m : ℝ) / Real.sqrt ((m : ℝ) - 1) =
        Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) :=
      (Real.sqrt_div (le_of_lt hm_pos) ((m : ℝ) - 1)).symm
    have h2' :
        (8 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ)) / (5 * Real.sqrt ((m : ℝ) - 1)) =
          (8 / 5 : ℝ) * ((m : ℝ) + 1) * (Real.sqrt (m : ℝ) / Real.sqrt ((m : ℝ) - 1)) := by
      ring
    rw [h1, h2', h2]
    ring
  -- Upper bound sharpenedConstantCurvEnergyConst m < sRatio * Enew_ub_rat:
  have hnew_lt :
      sharpenedConstantCurvEnergyConst m <
        sRatio *
          ((2 * ((m : ℝ) * ((90 / 53 : ℝ) +
              3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) /
            (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2))) := by
    unfold sharpenedConstantCurvEnergyConst
    have hs_eq : Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) = sRatio := rfl
    have hrhs_assoc :
        sRatio *
          ((2 * ((m : ℝ) * ((90 / 53 : ℝ) +
              3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) /
            (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2))) =
        (sRatio *
          (2 * ((m : ℝ) * ((90 / 53 : ℝ) +
              3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))))) /
            (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2)) := by
      ring
    rw [hinv_s, hs_eq, hrhs_assoc]
    refine div_lt_div_of_pos_right ?_ hden_new_pos
    have hdiff_num :
        sRatio *
            (2 * ((m : ℝ) * ((90 / 53 : ℝ) +
                3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
              (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) -
          2 * ((m : ℝ) *
              (sharpTelescopingSlope m +
                3 * ((((m : ℝ) - 1) / (m : ℝ)) * sRatio) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * sRatio *
              ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3))) =
          2 * ((m : ℝ) * ((90 / 53 : ℝ) * sRatio - sharpTelescopingSlope m)) := by
      ring
    have hm_ss : 0 < 2 * ((m : ℝ) * ((90 / 53 : ℝ) * sRatio - sharpTelescopingSlope m)) :=
      mul_pos two_pos (mul_pos hm_pos (sub_pos.mpr hss_lt))
    linarith
  -- Compare Enew_ub_rat < Ezhao_rat via the degree-6 positive-coefficient polynomial!
  have hrat_lt :
      (2 * ((m : ℝ) * ((90 / 53 : ℝ) +
          3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
        (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) /
        (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2)) <
      (9 * ((m : ℝ) - 1) + (8 / 5 : ℝ) * ((m : ℝ) + 1)) /
        (1 - (4 * (2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2)) / (25 * ((m : ℝ) - 1) ^ 2)) := by
    have hpoly :
        (9 * ((m : ℝ) - 1) + (8 / 5 : ℝ) * ((m : ℝ) + 1)) /
            (1 - (4 * (2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2)) / (25 * ((m : ℝ) - 1) ^ 2)) -
          (2 * ((m : ℝ) * ((90 / 53 : ℝ) +
              3 * (((m : ℝ) - 1) / (m : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 3))) +
            (2 / 3 : ℝ) * ((((m : ℝ) + 1) * ((m : ℝ) + 4)) / ((m : ℝ) + 3)))) /
            (1 - (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 3) / (9 * ((m : ℝ) - 1) ^ 2)) =
          (11309 * m2 ^ 6 + 151920 * m2 ^ 5 + 581384 * m2 ^ 4 + 1108008 * m2 ^ 3 +
            1219685 * m2 ^ 2 + 749136 * m2 + 196686) /
          (53 * (m2 + 5) * (7 * m2 ^ 2 + 14 * m2 + 6) * (17 * m2 ^ 2 + 30 * m2 + 9)) := by
      rw [hm_eq]
      have h1 : m2 + 2 ≠ 0 := by linarith
      have h2 : m2 + 2 - 1 ≠ 0 := by linarith
      have h2' : m2 + 1 ≠ 0 := by linarith
      have h3 : m2 + 2 + 3 ≠ 0 := by linarith
      have h4 : m2 + 5 ≠ 0 := by linarith
      have h5 : 7 * m2 ^ 2 + 14 * m2 + 6 ≠ 0 := by positivity
      have h6 : 17 * m2 ^ 2 + 30 * m2 + 9 ≠ 0 := by positivity
      have hd1_eq :
          1 - 4 * (2 * (m2 + 2) ^ 2 - 3 * (m2 + 2) + 2) / (25 * (m2 + 2 - 1) ^ 2) =
            (17 * m2 ^ 2 + 30 * m2 + 9) / (25 * (m2 + 1) ^ 2) := by
        field_simp [h2, h2']; ring
      have hd2_eq :
          1 - (2 * (m2 + 2) ^ 2 - 4 * (m2 + 2) + 3) / (9 * (m2 + 2 - 1) ^ 2) =
            (7 * m2 ^ 2 + 14 * m2 + 6) / (9 * (m2 + 1) ^ 2) := by
        field_simp [h2, h2']; ring
      rw [hd1_eq, hd2_eq]
      field_simp [h1, h2, h2', h3, h4, h5, h6]
      ring
    have hpos_diff :
        0 < (11309 * m2 ^ 6 + 151920 * m2 ^ 5 + 581384 * m2 ^ 4 + 1108008 * m2 ^ 3 +
            1219685 * m2 ^ 2 + 749136 * m2 + 196686) /
          (53 * (m2 + 5) * (7 * m2 ^ 2 + 14 * m2 + 6) * (17 * m2 ^ 2 + 30 * m2 + 9)) := by
      positivity
    linarith
  refine ⟨hpos_new, ?_⟩
  rw [hzhao_eq]
  exact lt_trans hnew_lt (mul_lt_mul_of_pos_left hrat_lt hsRatio_pos)

end TruthMines.YauMinimalHypersurfaceEigenvalue
