module

public import Mathlib.Algebra.Polynomial.Roots
public import TruthMines.Results.BlackHoleUniqueness.DistortedExtremalKerrPolarCharts

/-!
# Supporting Marked Killing-Pair Obstruction and Extremal Kerr Coordinate Bridges

Provides two internal building blocks used by `UnmarkedNonIsometry.lean` and `Main.lean`:

1. **Marked Killing-pair Gram obstruction (`distortedExtremalKerr_not_marked_isometric`)**:
   After `UnmarkedNonIsometry.lean` upgrades any unmarked `C²` local isometry to `C^∞` and locks
   the Killing frame `(∂_v, ∂_φ)` via Weyl-curvature trace invariants, this module rules out
   oriented marked local isometries using the universal Killing 2-plane Gram determinant
   `G_{00} G_{33} - G_{03}² = -4 a₀⁴ r² (1 - y²)` and the order-`m` polynomial root obstruction
   `dekNonIsomPoly m` at the first differing multipole `m ∈ [2, N]`.
2. **Zero-multipole bridges to textbook extremal Kerr**:
   Identifies the `q = 0` cylindrical metric with standard ingoing Eddington–Finkelstein extremal
   Kerr (`extremalKerrMetric4_eq_pullback_standardIngoingEF`) and exterior Boyer–Lindquist extremal
   Kerr (`boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Oriented stationary-axisymmetric marked local isometries and Killing Gram invariants -/

/-- Oriented stationary-axisymmetric local `C¹` diffeomorphism-isometry
`ψ : (U₁, g₁, K₁, J₁) → (U₂, g₂, K₂, J₂)` preserving the 4D Lorentzian metric (`ψ* g₂ = g₁`),
spacetime orientation (`det(Dψ) > 0`), the marked horizon-generating Killing vector field
(`ψ_* K₁ = K₂`), and the marked `2π`-periodic axial Killing vector field (`ψ_* J₁ = J₂`). -/
structure IsLocalOrientedAxisymMarkedIsometry4
    (g₁ g₂ : Sym2Field4) (K₁ K₂ J₁ J₂ : VecField4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ 1 ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_pos : ∀ x ∈ U₁,
    0 < (Matrix.of fun μ ν : Fin 4 => pderiv4 ν (fun z => ψ z μ) x).det
  pullback_metric : ∀ x ∈ U₁, ∀ u v : Vec4,
    bilinForm4 (g₂ (ψ x)) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = bilinForm4 (g₁ x) u v
  pushforward_killing : ∀ x ∈ U₁, fderiv ℝ ψ x (K₁ x) = K₂ (ψ x)
  pushforward_axial : ∀ x ∈ U₁, fderiv ℝ ψ x (J₁ x) = J₂ (ψ x)

private lemma bilinForm4_basisVec4 (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    bilinForm4 M (basisVec4 a) (basisVec4 b) = M a b := by
  unfold bilinForm4
  simp [basisVec4_apply]

/-- Universal Killing 2-plane Gram determinant identity:
`G_{00} G_{33} - G_{03}² = -4 a₀⁴ r² (1 - y²)` wherever `distortedExtremalKerrB a₀ N q r y ≠ 0`. -/
lemma dek_killing_gram_det (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4)
    (hB : distortedExtremalKerrB a₀ N q (x 1) (x 2) ≠ 0) :
    let G := distortedExtremalKerrMetric4 a₀ N q x
    G 0 0 * G 3 3 - (G 0 3) ^ 2 = -4 * a₀ ^ 4 * (x 1) ^ 2 * (1 - (x 2) ^ 2) := by
  dsimp only
  have hent := distortedExtremalKerrMetric4_entries a₀ N q x
  have heu : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ≠ 0 := Real.exp_ne_zero _
  have hden : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) *
      distortedExtremalKerrB a₀ N q (x 1) (x 2) ≠ 0 := mul_ne_zero heu hB
  have hADt := weylErnst_A_Dt_eq a₀ N q (x 1) (x 2)
  rw [hent.1, hent.2.2.2.1, hent.2.2.2.2.2.2.1]
  dsimp only at hden ⊢
  apply sub_eq_zero.mp
  field_simp [heu, hB]
  linear_combination
    -4 * a₀ ^ 4 * (x 1) ^ 2 * (Real.exp (2 * weylPotentialU N q (x 1) (x 2))) ^ 2 * hADt

private lemma marked_isometry_preserves_killing_gram
    {g₁ g₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hψ : IsLocalOrientedAxisymMarkedIsometry4 g₁ g₂
      horizonGeneratorVec4 horizonGeneratorVec4 axialVec4 axialVec4 U₁ U₂ ψ)
    {x : Vec4} (hx : x ∈ U₁) :
    g₂ (ψ x) 0 0 = g₁ x 0 0 ∧
    g₂ (ψ x) 0 3 = g₁ x 0 3 ∧
    g₂ (ψ x) 3 3 = g₁ x 3 3 := by
  have hk := hψ.pushforward_killing x hx
  have hj := hψ.pushforward_axial x hx
  dsimp [horizonGeneratorVec4, axialVec4] at hk hj
  have h00 := hψ.pullback_metric x hx (basisVec4 0) (basisVec4 0)
  have h03 := hψ.pullback_metric x hx (basisVec4 0) (basisVec4 3)
  have h33 := hψ.pullback_metric x hx (basisVec4 3) (basisVec4 3)
  rw [hk, bilinForm4_basisVec4, bilinForm4_basisVec4] at h00
  rw [hk, hj, bilinForm4_basisVec4, bilinForm4_basisVec4] at h03
  rw [hj, bilinForm4_basisVec4, bilinForm4_basisVec4] at h33
  exact ⟨h00, h03, h33⟩

/-! ### 2. Division-free `G_{03} / r` numerator and 2D segment-slope quotient decomposition -/

/-- Smooth 2D reduced numerator `dekF03 / r` of `distortedExtremalKerrMetric4 · · · · 0 3`. -/
private def dekF03Red (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  -a₀ * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) +
      4 * a₀ * r ^ 2 + r ^ 3) + a₀ * dekDDt a₀ N q r y * r ^ 3 +
    4 * a₀ ^ 2 * r ^ 2 * dekCombCt a₀ N q r y

private lemma dekF03_eq_r_mul_dekF03Red (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekF03 a₀ N q r y = r * dekF03Red a₀ N q r y := by
  unfold dekF03 dekF03Red
  ring

private lemma contDiff_dekF03Red_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF03Red a₀ N q)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekF03Red a₀ N q p.1 p.2)
  unfold dekF03Red
  have hddt := contDiff_dekDDt a₀ N q
  have hcct := contDiff_dekCombCt a₀ N q
  fun_prop

private lemma dek_horizon_num_den_eval (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    dekF03Red a₀ N q 0 y = 4 * a₀ ^ 4 * (1 - y ^ 2) ∧
    dekF33 a₀ N q 0 y = 4 * a₀ ^ 4 * (1 - y ^ 2) ∧
    dekDen a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) ∧
    dekF01 a₀ N q 0 y = a₀ ^ 4 * (1 + y ^ 2) ^ 2 ∧
    dekF00 a₀ N q 0 y = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dekF03Red; ring
  · unfold dekF33; ring
  · unfold dekDen dekEUs dekBs; ring
  · unfold dekF01; ring
  · unfold dekF00; ring

private def segSlope1 (f : ℝ → ℝ → ℝ) (r₁ r₂ y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (fun s => f s y) (r₂ + t * (r₁ - r₂))

private def segSlope2 (f : ℝ → ℝ → ℝ) (r y₁ y₂ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (f r) (y₂ + t * (y₁ - y₂))

private lemma continuous_segSlope1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => segSlope1 f p.1.1 p.1.2 p.2) := by
  let dr : ℝ × ℝ → ℝ := fun q => fderiv ℝ (Function.uncurry f) q (1, 0)
  have hdr_cont : Continuous dr :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
  have hdr_eq : ∀ u y : ℝ, deriv (fun s => f s y) u = dr (u, y) := by
    intro u y
    have hd : DifferentiableAt ℝ (Function.uncurry f) (u, y) :=
      hf.contDiffAt.differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u y)
    exact (hd.hasFDerivAt.comp_hasDerivAt u hl).deriv
  have heq : (fun p : (ℝ × ℝ) × ℝ => segSlope1 f p.1.1 p.1.2 p.2) =
      fun p : (ℝ × ℝ) × ℝ =>
        ∫ t in (0 : ℝ)..1, dr (p.1.2 + t * (p.1.1 - p.1.2), p.2) := by
    ext ⟨⟨r₁, r₂⟩, y⟩
    unfold segSlope1
    refine intervalIntegral.integral_congr fun t _ => hdr_eq _ y
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact hdr_cont.comp (by fun_prop)

private lemma continuous_segSlope2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => segSlope2 f p.1 p.2.1 p.2.2) := by
  let dy : ℝ × ℝ → ℝ := fun q => fderiv ℝ (Function.uncurry f) q (0, 1)
  have hdy_cont : Continuous dy :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
  have hdy_eq : ∀ r v : ℝ, deriv (f r) v = dy (r, v) := by
    intro r v
    have hd : DifferentiableAt ℝ (Function.uncurry f) (r, v) :=
      hf.contDiffAt.differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (r, s)) (0, 1) v :=
      (hasDerivAt_const v r).prodMk (hasDerivAt_id v)
    exact (hd.hasFDerivAt.comp_hasDerivAt v hl).deriv
  have heq : (fun p : ℝ × (ℝ × ℝ) => segSlope2 f p.1 p.2.1 p.2.2) =
      fun p : ℝ × (ℝ × ℝ) =>
        ∫ t in (0 : ℝ)..1, dy (p.1, p.2.2 + t * (p.2.1 - p.2.2)) := by
    ext ⟨r, ⟨y₁, y₂⟩⟩
    unfold segSlope2
    refine intervalIntegral.integral_congr fun t _ => hdy_eq r _
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact hdy_cont.comp (by fun_prop)

@[simp] private lemma expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope, dslope_same, Real.deriv_exp]

@[fun_prop] private lemma continuous_expSlope : Continuous expSlope :=
  contDiff_expSlope.continuous

def dekSingleUnpulledLim (a₀ y u₀ p₀ s₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m00 := 2 * a₀ ^ 2 * (-2 * p₀ * y ^ 5 + 4 * p₀ * y ^ 3 - 10 * p₀ * y -
    2 * s₀ * y ^ 4 + 12 * s₀ * y ^ 2 - 2 * s₀ +
    u₀ * y ^ 6 + 7 * u₀ * y ^ 4 + 3 * u₀ * y ^ 2 - 3 * u₀) / (y ^ 2 + 1) ^ 2
  let m01 := -2 * a₀ ^ 2 * (-2 * p₀ * y ^ 3 - 2 * p₀ * y - 2 * s₀ * y ^ 2 + 2 * s₀ +
    u₀ * y ^ 4 + 6 * u₀ * y ^ 2 - 3 * u₀) / (y ^ 2 + 1)
  let m03 := 8 * a₀ ^ 2 * (2 * p₀ * y ^ 3 - 2 * p₀ * y + 3 * s₀ * y ^ 2 - s₀) / (y ^ 2 + 1) ^ 2
  let m13 := -8 * a₀ ^ 2 * (s₀ + u₀ * y ^ 2 - u₀) / (y ^ 2 + 1)
  let m22 := 2 * a₀ ^ 2 * (-2 * p₀ * y - 2 * s₀ + u₀ * y ^ 2 + u₀) / (y ^ 2 - 1)
  let m33 := -8 * a₀ ^ 2 * (y ^ 2 - 1) * (-2 * p₀ * y - 2 * s₀ + u₀ * y ^ 2 + u₀) / (y ^ 2 + 1) ^ 2
  !![m00, m01, 0,   m03;
     m01, 0,   0,   m13;
     0,   0,   m22, 0;
     m03, m13, 0,   m33]

private lemma contDiff_deriv_of_contDiff_top {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv u) := by
  have heq : deriv u = fun x : ℝ => fderiv ℝ u x 1 := funext fun x => rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hu.fderiv_right (by simp))

private lemma sub_mul_segSlope1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (r₁ r₂ y : ℝ) :
    (r₁ - r₂) * segSlope1 f r₁ r₂ y = f r₁ y - f r₂ y := by
  have hfy : ContDiff ℝ (⊤ : ℕ∞) (fun s => f s y) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  let g : ℝ → ℝ := fun t => f (r₂ + t * (r₁ - r₂)) y
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (deriv (fun s => f s y) (r₂ + t * (r₁ - r₂)) * (r₁ - r₂)) t := by
    intro t
    have h1 : HasDerivAt (fun s => f s y)
        (deriv (fun s => f s y) (r₂ + t * (r₁ - r₂))) (r₂ + t * (r₁ - r₂)) :=
      (hfy.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => r₂ + u * (r₁ - r₂)) (r₁ - r₂) t := by
      simpa using ((hasDerivAt_id t).mul_const (r₁ - r₂)).const_add r₂
    exact h1.comp t h2
  have hd_cont : Continuous (deriv (fun s => f s y)) :=
    (contDiff_deriv_of_contDiff_top hfy).continuous
  have hg'_cont : Continuous
      (fun t => deriv (fun s => f s y) (r₂ + t * (r₁ - r₂)) * (r₁ - r₂)) :=
    (hd_cont.comp (by fun_prop)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hscale : (∫ t in (0 : ℝ)..1,
      deriv (fun s => f s y) (r₂ + t * (r₁ - r₂)) * (r₁ - r₂)) =
      (r₁ - r₂) * segSlope1 f r₁ r₂ y := by
    unfold segSlope1
    simp_rw [mul_comm _ (r₁ - r₂)]
    exact intervalIntegral.integral_const_mul (r₁ - r₂) _
  rw [← hscale, hftc]
  dsimp [g]
  ring_nf

private lemma sub_mul_segSlope2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (r y₁ y₂ : ℝ) :
    (y₁ - y₂) * segSlope2 f r y₁ y₂ = f r y₁ - f r y₂ := by
  have heq : segSlope2 f r y₁ y₂ = hadamardQuotY f y₂ r y₁ := rfl
  rw [heq]
  exact sub_mul_hadamardQuotY hf y₂ r y₁

private lemma segSlope2_same (f : ℝ → ℝ → ℝ) (r y : ℝ) :
    segSlope2 f r y y = deriv (f r) y := by
  unfold segSlope2
  simp

private def quotSlopeR (N_fn D_fn : ℝ → ℝ → ℝ) (r₁ r₂ y₁ y₂ : ℝ) : ℝ :=
  (segSlope1 N_fn r₁ r₂ y₁ * D_fn r₂ y₂ - N_fn r₂ y₂ * segSlope1 D_fn r₁ r₂ y₁) /
    (D_fn r₁ y₁ * D_fn r₂ y₂)

private def quotSlopeY (N_fn D_fn : ℝ → ℝ → ℝ) (r₁ r₂ y₁ y₂ : ℝ) : ℝ :=
  (segSlope2 N_fn r₂ y₁ y₂ * D_fn r₂ y₂ - N_fn r₂ y₂ * segSlope2 D_fn r₂ y₁ y₂) /
    (D_fn r₁ y₁ * D_fn r₂ y₂)

private lemma quot_sub_linear_decomp {N_fn D_fn : ℝ → ℝ → ℝ}
    (hN : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry N_fn))
    (hD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry D_fn))
    {r₁ r₂ y₁ y₂ : ℝ} (hD₁ : D_fn r₁ y₁ ≠ 0) (hD₂ : D_fn r₂ y₂ ≠ 0) :
    N_fn r₁ y₁ / D_fn r₁ y₁ - N_fn r₂ y₂ / D_fn r₂ y₂ =
      (r₁ - r₂) * quotSlopeR N_fn D_fn r₁ r₂ y₁ y₂ +
        (y₁ - y₂) * quotSlopeY N_fn D_fn r₁ r₂ y₁ y₂ := by
  have hN1 := sub_mul_segSlope1 hN r₁ r₂ y₁
  have hN2 := sub_mul_segSlope2 hN r₂ y₁ y₂
  have hD1 := sub_mul_segSlope1 hD r₁ r₂ y₁
  have hD2 := sub_mul_segSlope2 hD r₂ y₁ y₂
  unfold quotSlopeR quotSlopeY
  rw [div_sub_div _ _ hD₁ hD₂]
  have hprod : D_fn r₁ y₁ * D_fn r₂ y₂ ≠ 0 := mul_ne_zero hD₁ hD₂
  apply sub_eq_zero.mp
  field_simp [hprod]
  linear_combination -D_fn r₂ y₂ * (hN1 + hN2) + N_fn r₂ y₂ * (hD1 + hD2)
private lemma quotSlopeY_dek_at_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    quotSlopeY (dekF33 a₀ N q) (dekDen a₀ N q) 0 0 y y =
      -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 ∧
    quotSlopeY (dekF03Red a₀ N q) (dekDen a₀ N q) 0 0 y y =
      -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have h1py2 : 1 + y ^ 2 ≠ 0 := by positivity
  have hF33_fn : dekF33 a₀ N q 0 = fun s => 4 * a₀ ^ 4 * (1 - s ^ 2) :=
    funext fun s => (dek_horizon_num_den_eval a₀ N q s).2.1
  have hF03_fn : dekF03Red a₀ N q 0 = fun s => 4 * a₀ ^ 4 * (1 - s ^ 2) :=
    funext fun s => (dek_horizon_num_den_eval a₀ N q s).1
  have hDen_fn : dekDen a₀ N q 0 = fun s => a₀ ^ 2 * (1 + s ^ 2) :=
    funext fun s => (dek_horizon_num_den_eval a₀ N q s).2.2.1
  have hd_num : deriv (fun s : ℝ => 4 * a₀ ^ 4 * (1 - s ^ 2)) y = -8 * a₀ ^ 4 * y := by
    have h : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 4 * (1 - s ^ 2)) (-8 * a₀ ^ 4 * y) y :=
      (((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).const_mul (4 * a₀ ^ 4)).congr_deriv (by ring)
    exact h.deriv
  have hd_den : deriv (fun s : ℝ => a₀ ^ 2 * (1 + s ^ 2)) y = 2 * a₀ ^ 2 * y := by
    have h : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (1 + s ^ 2)) (2 * a₀ ^ 2 * y) y :=
      (((hasDerivAt_pow 2 y).const_add (1 : ℝ)).const_mul (a₀ ^ 2)).congr_deriv (by ring)
    exact h.deriv
  constructor
  · unfold quotSlopeY
    rw [segSlope2_same, segSlope2_same, hF33_fn, hDen_fn, hd_num, hd_den]
    field_simp [ha_ne, h1py2]; ring
  · unfold quotSlopeY
    rw [segSlope2_same, segSlope2_same, hF03_fn, hDen_fn, hd_num, hd_den]
    field_simp [ha_ne, h1py2]; ring

/-! ### 3. Order-`m` Killing Gram obstruction polynomial `dekNonIsomPoly` -/

/-- Order-`m` Killing Gram obstruction polynomial whose evaluation at `y` equals
`((y² + 1)² / (8 a₀² Δc)) * (Δ_{03}(y) - ((3 - y²) / 4) Δ_{33}(y))`. -/
def dekNonIsomPoly (m : ℕ) : Polynomial ℝ :=
  let P0 := legendrePoly m
  let P1 := legendrePoly (m - 1)
  let P2 := legendrePoly (m - 2)
  let S := X * P1 - P2
  (C 2 * X * (X ^ 2 - 1) * P1 + (C 3 * X ^ 2 - 1) * S) +
    C (1 / 4 : ℝ) * (C 3 - X ^ 2) * (X ^ 2 - 1) * ((X ^ 2 + 1) * P0 - C 2 * X * P1 - C 2 * S)

lemma dekNonIsomPoly_eval_eq (a₀ Δc y : ℝ) (m : ℕ) :
    let u₀ := Δc * legendreP m y
    let p₀ := Δc * legendreP (m - 1) y
    let s₀ := Δc * (y * legendreP (m - 1) y - legendreP (m - 2) y)
    dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 3 -
      ((3 - y ^ 2) / 4) * dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 3 3 =
    8 * a₀ ^ 2 * Δc * (dekNonIsomPoly m).eval y / (y ^ 2 + 1) ^ 2 := by
  dsimp only
  have hy2p1 : y ^ 2 + 1 ≠ 0 := by positivity
  unfold dekNonIsomPoly dekSingleUnpulledLim legendreP
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  field_simp [hy2p1]
  ring

lemma dekNonIsomPoly_deriv_eval_one {m : ℕ} (hm : 2 ≤ m) :
    (dekNonIsomPoly m).derivative.eval 1 = 2 * (m : ℝ) + 4 := by
  let P0 := legendrePoly m
  let P1 := legendrePoly (m - 1)
  let P2 := legendrePoly (m - 2)
  let S := X * P1 - P2
  let A := C (1 / 4 : ℝ) * (C 3 - X ^ 2) * (X ^ 2 - 1)
  let Q := (X ^ 2 + 1) * P0 - C 2 * X * P1 - C 2 * S
  have hP0_1 : P0.eval 1 = 1 := legendreP_eval_one m
  have hP1_1 : P1.eval 1 = 1 := legendreP_eval_one (m - 1)
  have hP2_1 : P2.eval 1 = 1 := legendreP_eval_one (m - 2)
  have hdP1_1 : P1.derivative.eval 1 = ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) + 1) / 2 := by
    rw [← deriv_legendreP (m - 1) 1, deriv_legendreP_one]
  have hdP2_1 : P2.derivative.eval 1 = ((m - 2 : ℕ) : ℝ) * (((m - 2 : ℕ) : ℝ) + 1) / 2 := by
    rw [← deriv_legendreP (m - 2) 1, deriv_legendreP_one]
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm]; norm_num
  rw [hm1_cast] at hdP1_1
  rw [hm2_cast] at hdP2_1
  have hS_1 : S.eval 1 = 0 := by
    dsimp [S]; simp [hP1_1, hP2_1]
  have hdS_1 : S.derivative.eval 1 = (m : ℝ) := by
    dsimp [S]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul,
      eval_sub, eval_add, eval_mul, eval_X, hP1_1, hdP1_1, hdP2_1]
    ring
  have hA_1 : A.eval 1 = 0 := by dsimp [A]; simp
  have hQ_1 : Q.eval 1 = 0 := by
    dsimp [Q]; simp [hP0_1, hP1_1, hS_1]; ring
  have hsplit : dekNonIsomPoly m =
      (C 2 * X * P1) * (X ^ 2 - 1) + (C 3 * X ^ 2 - 1) * S + A * Q := by
    unfold dekNonIsomPoly
    dsimp only [P0, P1, P2, S, A, Q]
    ring
  rw [hsplit]
  have hd1 : ((C 2 * X * P1) * (X ^ 2 - 1)).derivative.eval 1 = 4 := by
    rw [derivative_mul]
    have hdx : (X ^ 2 - (1 : Polynomial ℝ)).derivative.eval 1 = 2 := by
      rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
      norm_num [eval_mul, eval_C, eval_X, eval_pow]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one, hP1_1, hdx]
    ring
  have hd2 : ((C 3 * X ^ 2 - 1) * S).derivative.eval 1 = 2 * (m : ℝ) := by
    rw [derivative_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one, hS_1, hdS_1]
    ring
  have hd3 : (A * Q).derivative.eval 1 = 0 := by
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hA_1, hQ_1]
    ring
  rw [derivative_add, derivative_add, eval_add, eval_add, hd1, hd2, hd3]
  ring

lemma dekNonIsomPoly_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    dekNonIsomPoly m ≠ 0 := by
  intro h0
  have hd := dekNonIsomPoly_deriv_eval_one hm
  rw [h0, derivative_zero, eval_zero] at hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  linarith

private lemma exists_good_horizon_y {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ y₁ ∈ Ioo a b, y₁ ≠ 0 ∧ 1 - y₁ ^ 2 ≠ 0 ∧ (dekNonIsomPoly m).eval y₁ ≠ 0 := by
  let P : Polynomial ℝ := X * (1 - X ^ 2) * dekNonIsomPoly m
  have hX_ne : (X : Polynomial ℝ) ≠ 0 := X_ne_zero
  have h1mX2_ne : (1 - X ^ 2 : Polynomial ℝ) ≠ 0 := by
    intro h
    have he := congr_arg (Polynomial.eval 0) h
    rw [eval_sub, eval_one, eval_pow, eval_X, eval_zero] at he
    norm_num at he
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero hX_ne h1mX2_ne) (dekNonIsomPoly_ne_zero hm)
  have hroots_fin : {y : ℝ | P.eval y = 0}.Finite :=
    (P.roots.toFinset.finite_toSet).subset fun _ hy =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hy))
  have hinf : (Ioo a b \ {y : ℝ | P.eval y = 0}).Infinite :=
    (Set.Ioo_infinite hab).sdiff hroots_fin
  obtain ⟨y₁, hy₁_in, hy₁_not_root⟩ := hinf.nonempty
  have hP_eval : P.eval y₁ ≠ 0 := hy₁_not_root
  dsimp [P] at hP_eval
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X] at hP_eval
  exact ⟨y₁, hy₁_in,
    fun h => hP_eval (by rw [h]; ring),
    fun h => hP_eval (by rw [h]; ring),
    fun h => hP_eval (by rw [h]; ring)⟩

/-! ### 4. Order-`m` transverse difference limits for arbitrary multipole pairs `(q, q')` -/

private lemma exp_mul_sub_eq_pow_mul {m : ℕ} (a : ℝ) {F₁ F₂ rem : ℝ → ℝ}
    (hdiff : ∀ r, F₁ r - F₂ r = r ^ m * rem r) (r : ℝ) :
    Real.exp (a * F₁ r) - Real.exp (a * F₂ r) =
      r ^ m * (Real.exp (a * F₂ r) * a * rem r * expSlope (a * (r ^ m * rem r))) := by
  have hexp : Real.exp (a * F₁ r) =
      Real.exp (a * F₂ r) * Real.exp (a * (F₁ r - F₂ r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, hdiff r]
  have hsl := mul_expSlope (a * (r ^ m * rem r))
  calc
    Real.exp (a * F₂ r) * Real.exp (a * (r ^ m * rem r)) - Real.exp (a * F₂ r)
      = Real.exp (a * F₂ r) * (Real.exp (a * (r ^ m * rem r)) - 1) := by ring
    _ = Real.exp (a * F₂ r) * ((a * (r ^ m * rem r)) * expSlope (a * (r ^ m * rem r))) := by
          rw [← hsl]
    _ = r ^ m * (Real.exp (a * F₂ r) * a * rem r * expSlope (a * (r ^ m * rem r))) := by ring

private lemma sum_Icc_diff_factor_pow {N m : ℕ} (hm2 : 2 ≤ m) {q q' : ℕ → ℝ}
    (hagree : ∀ k ∈ Finset.Icc 2 N, k < m → q k = q' k)
    (w : ℕ → ℝ) :
    (∀ r : ℝ,
      (∑ k ∈ Finset.Icc 2 N, q k * r ^ k * w k) -
        (∑ k ∈ Finset.Icc 2 N, q' k * r ^ k * w k) =
      r ^ m * (∑ k ∈ Finset.Icc m N, (q k - q' k) * r ^ (k - m) * w k)) ∧
    (m ≤ N →
      (∑ k ∈ Finset.Icc m N, (q k - q' k) * (0 : ℝ) ^ (k - m) * w k) =
        (q m - q' m) * w m) := by
  constructor
  · intro r
    rw [← Finset.sum_sub_distrib]
    have hsplit : (∑ k ∈ Finset.Icc 2 N, (q k * r ^ k * w k - q' k * r ^ k * w k)) =
        ∑ k ∈ (Finset.Icc 2 N).filter (fun k => m ≤ k),
          (q k - q' k) * r ^ k * w k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hmk : m ≤ k
      · simp [hmk]; ring
      · simp only [hmk, ↓reduceIte]
        rw [hagree k hk (by omega)]; ring
    have hfilt : (Finset.Icc 2 N).filter (fun k => m ≤ k) = Finset.Icc m N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : r ^ k = r ^ m * r ^ (k - m) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  · intro hmN
    have hm_mem : m ∈ Finset.Icc m N := Finset.mem_Icc.mpr ⟨le_rfl, hmN⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hkm
      have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub_ne : k - m ≠ 0 := by omega
      simp [zero_pow hsub_ne]
    · intro hnot; exact absurd hm_mem hnot

set_option maxHeartbeats 800000 in
private lemma tendsto_dek_pair_diff_H03_K33 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) {q q' : ℕ → ℝ}
    (hagree : ∀ k ∈ Finset.Icc 2 N, k < m → q k = q' k)
    (y : ℝ) (_hy : |y| < 1) :
    let Δc := q m - q' m
    let u₀ := Δc * legendreP m y
    let p₀ := Δc * legendreP (m - 1) y
    let s₀ := Δc * (y * legendreP (m - 1) y - legendreP (m - 2) y)
    Tendsto
      (fun r =>
        (dekF03Red a₀ N q r y / dekDen a₀ N q r y -
          dekF03Red a₀ N q' r y / dekDen a₀ N q' r y) / r ^ m)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 3)) ∧
    Tendsto
      (fun r =>
        (dekF33 a₀ N q r y / dekDen a₀ N q r y -
          dekF33 a₀ N q' r y / dekDen a₀ N q' r y) / r ^ m)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 3 3)) := by
  dsimp only
  set Δc := q m - q' m
  set u₀ := Δc * legendreP m y
  set p₀ := Δc * legendreP (m - 1) y
  set s₀ := Δc * (y * legendreP (m - 1) y - legendreP (m - 2) y)
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have hy2p1 : y ^ 2 + 1 ≠ 0 := by positivity
  have hm0 : m ≠ 0 := by omega
  have hr0_pow : (0 : ℝ) ^ m = 0 := zero_pow hm0
  let remU : ℝ → ℝ := fun r => ∑ k ∈ Finset.Icc m N, (q k - q' k) * r ^ (k - m) * legendreP k y
  let remPhi : ℝ → ℝ := fun r =>
    ∑ k ∈ Finset.Icc m N, (q k - q' k) * r ^ (k - m) * legendreP (k - 1) y
  let remSig : ℝ → ℝ := fun r =>
    ∑ k ∈ Finset.Icc m N, (q k - q' k) * r ^ (k - m) *
      (y * legendreP (k - 1) y - legendreP (k - 2) y)
  have hU_fac := sum_Icc_diff_factor_pow hm2 hagree (fun k => legendreP k y)
  have hPhi_fac := sum_Icc_diff_factor_pow hm2 hagree (fun k => legendreP (k - 1) y)
  have hSig_fac := sum_Icc_diff_factor_pow hm2 hagree
    (fun k => y * legendreP (k - 1) y - legendreP (k - 2) y)
  have hU_diff : ∀ r, weylPotentialU N q r y - weylPotentialU N q' r y = r ^ m * remU r :=
    hU_fac.1
  have hPhi_diff : ∀ r, weylPotentialPhi N q r y - weylPotentialPhi N q' r y = r ^ m * remPhi r :=
    hPhi_fac.1
  have hSig_diff : ∀ r,
      weylPotentialSigma N q r y - weylPotentialSigma N q' r y = r ^ m * remSig r :=
    hSig_fac.1
  have hremU0 : remU 0 = u₀ := hU_fac.2 hmN
  have hremPhi0 : remPhi 0 = p₀ := hPhi_fac.2 hmN
  have hremSig0 : remSig 0 = s₀ := hSig_fac.2 hmN
  have hremU_c : Continuous remU := by dsimp [remU]; fun_prop
  have hremPhi_c : Continuous remPhi := by dsimp [remPhi]; fun_prop
  have hremSig_c : Continuous remSig := by dsimp [remSig]; fun_prop
  let U₂ : ℝ → ℝ := fun r => weylPotentialU N q' r y
  let Phi₂ : ℝ → ℝ := fun r => weylPotentialPhi N q' r y
  let Sig₂ : ℝ → ℝ := fun r => weylPotentialSigma N q' r y
  have hU₂_c : Continuous U₂ := by
    dsimp [U₂]; unfold weylPotentialU; fun_prop
  have hPhi₂_c : Continuous Phi₂ := by
    dsimp [Phi₂]; unfold weylPotentialPhi; fun_prop
  have hSig₂_c : Continuous Sig₂ := by
    dsimp [Sig₂]; unfold weylPotentialSigma; fun_prop
  have hU₂0 : U₂ 0 = 0 := by dsimp [U₂]; rw [weylPotentialU_eq_r_sq_mul]; simp
  have hPhi₂0 : Phi₂ 0 = 0 := by dsimp [Phi₂]; rw [weylPotentialPhi_eq_r_sq_mul]; simp
  have hSig₂0 : Sig₂ 0 = 0 := by dsimp [Sig₂]; rw [weylPotentialSigma_eq_r_sq_mul]; simp
  let dEU : ℝ → ℝ := fun r =>
    Real.exp (2 * U₂ r) * 2 * remU r * expSlope (2 * (r ^ m * remU r))
  let dEP2 : ℝ → ℝ := fun r =>
    Real.exp (2 * Phi₂ r) * 2 * remPhi r * expSlope (2 * (r ^ m * remPhi r))
  let dEPm2 : ℝ → ℝ := fun r =>
    Real.exp (-2 * Phi₂ r) * (-2) * remPhi r * expSlope (-2 * (r ^ m * remPhi r))
  let dEP4 : ℝ → ℝ := fun r =>
    Real.exp (4 * Phi₂ r) * 4 * remPhi r * expSlope (4 * (r ^ m * remPhi r))
  let dEPm4 : ℝ → ℝ := fun r =>
    Real.exp (-4 * Phi₂ r) * (-4) * remPhi r * expSlope (-4 * (r ^ m * remPhi r))
  have hdEU_eq : ∀ r, Real.exp (2 * weylPotentialU N q r y) =
      Real.exp (2 * U₂ r) + r ^ m * dEU r := fun r => by
    have h := exp_mul_sub_eq_pow_mul 2 hU_diff r
    dsimp [U₂, dEU] at h ⊢; linarith
  have hdEP2_eq : ∀ r, Real.exp (2 * weylPotentialPhi N q r y) =
      Real.exp (2 * Phi₂ r) + r ^ m * dEP2 r := fun r => by
    have h := exp_mul_sub_eq_pow_mul 2 hPhi_diff r
    dsimp [Phi₂, dEP2] at h ⊢; linarith
  have hdEPm2_eq : ∀ r, Real.exp (-2 * weylPotentialPhi N q r y) =
      Real.exp (-2 * Phi₂ r) + r ^ m * dEPm2 r := fun r => by
    have h := exp_mul_sub_eq_pow_mul (-2) hPhi_diff r
    dsimp [Phi₂, dEPm2] at h ⊢; linarith
  have hdEP4_eq : ∀ r, Real.exp (4 * weylPotentialPhi N q r y) =
      Real.exp (4 * Phi₂ r) + r ^ m * dEP4 r := fun r => by
    have h := exp_mul_sub_eq_pow_mul 4 hPhi_diff r
    dsimp [Phi₂, dEP4] at h ⊢; linarith
  have hdEPm4_eq : ∀ r, Real.exp (-4 * weylPotentialPhi N q r y) =
      Real.exp (-4 * Phi₂ r) + r ^ m * dEPm4 r := fun r => by
    have h := exp_mul_sub_eq_pow_mul (-4) hPhi_diff r
    dsimp [Phi₂, dEPm4] at h ⊢; linarith
  have hdEU0 : dEU 0 = 2 * u₀ := by
    dsimp [dEU]; rw [hU₂0, hr0_pow, hremU0]; simp
  have hdEP2_0 : dEP2 0 = 2 * p₀ := by
    dsimp [dEP2]; rw [hPhi₂0, hr0_pow, hremPhi0]; simp
  have hdEPm2_0 : dEPm2 0 = -2 * p₀ := by
    dsimp [dEPm2]; rw [hPhi₂0, hr0_pow, hremPhi0]; simp
  have hdEP4_0 : dEP4 0 = 4 * p₀ := by
    dsimp [dEP4]; rw [hPhi₂0, hr0_pow, hremPhi0]; simp
  have hdEPm4_0 : dEPm4 0 = -4 * p₀ := by
    dsimp [dEPm4]; rw [hPhi₂0, hr0_pow, hremPhi0]; simp
  let X₂ : ℝ → ℝ := fun r => r + 2 * a₀ * Sig₂ r
  let C₂ : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (Real.exp (2 * Phi₂ r) + Real.exp (-2 * Phi₂ r))
  let S₂ : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (Real.exp (2 * Phi₂ r) - Real.exp (-2 * Phi₂ r))
  let A₂ : ℝ → ℝ := fun r => (X₂ r) ^ 2 - (1 - y ^ 2) * (C₂ r) ^ 2
  let B₂ : ℝ → ℝ := fun r => (X₂ r + a₀) ^ 2 + (y * C₂ r + S₂ r) ^ 2
  let Ct₂ : ℝ → ℝ := fun r => a₀ * (1 - y ^ 2) * C₂ r + X₂ r * (C₂ r + y * S₂ r)
  let Dt₂ : ℝ → ℝ := fun r =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 * Real.exp (4 * Phi₂ r) +
      (1 - y) ^ 4 * Real.exp (-4 * Phi₂ r)) +
      (1 - y ^ 2) * ((2 * a₀ + X₂ r) ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2))
  let EU₂ : ℝ → ℝ := fun r => Real.exp (2 * U₂ r)
  let dX : ℝ → ℝ := fun r => 2 * a₀ * remSig r
  let dC : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dEP2 r + dEPm2 r)
  let dS : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dEP2 r - dEPm2 r)
  let dA : ℝ → ℝ := fun r =>
    (2 * X₂ r + r ^ m * dX r) * dX r - (1 - y ^ 2) * (2 * C₂ r + r ^ m * dC r) * dC r
  let dB : ℝ → ℝ := fun r =>
    (2 * (X₂ r + a₀) + r ^ m * dX r) * dX r +
      (2 * (y * C₂ r + S₂ r) + r ^ m * (y * dC r + dS r)) * (y * dC r + dS r)
  let dCt : ℝ → ℝ := fun r =>
    a₀ * (1 - y ^ 2) * dC r + dX r * (C₂ r + y * S₂ r) +
      (X₂ r + r ^ m * dX r) * (dC r + y * dS r)
  let dDt : ℝ → ℝ := fun r =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 * dEP4 r + (1 - y) ^ 4 * dEPm4 r) +
      (1 - y ^ 2) * (2 * (2 * a₀ + X₂ r) + r ^ m * dX r) * dX r
  let dDen : ℝ → ℝ := fun r =>
    EU₂ r * dB r + dEU r * (B₂ r + r ^ m * dB r)
  let dEU_sq : ℝ → ℝ := fun r => (2 * EU₂ r + r ^ m * dEU r) * dEU r
  have hABCD_eq : ∀ r : ℝ,
      weylErnstA a₀ N q' r y = A₂ r ∧
      distortedExtremalKerrB a₀ N q' r y = B₂ r ∧
      weylErnstCt a₀ N q' r y = Ct₂ r ∧
      weylErnstDt a₀ N q' r y = Dt₂ r ∧
      weylErnstA a₀ N q r y = A₂ r + r ^ m * dA r ∧
      distortedExtremalKerrB a₀ N q r y = B₂ r + r ^ m * dB r ∧
      weylErnstCt a₀ N q r y = Ct₂ r + r ^ m * dCt r ∧
      weylErnstDt a₀ N q r y = Dt₂ r + r ^ m * dDt r := by
    intro r
    have hX1 : weylErnstX a₀ N q r y = X₂ r + r ^ m * dX r := by
      unfold weylErnstX; dsimp [X₂, dX, Sig₂]
      have hs := hSig_diff r; linear_combination 2 * a₀ * hs
    have hC1 : weylErnstC a₀ N q r y = C₂ r + r ^ m * dC r := by
      unfold weylErnstC; rw [hdEP2_eq r, hdEPm2_eq r]; dsimp [C₂, dC]; ring
    have hS1 : weylErnstS a₀ N q r y = S₂ r + r ^ m * dS r := by
      unfold weylErnstS; rw [hdEP2_eq r, hdEPm2_eq r]; dsimp [S₂, dS]; ring
    refine ⟨rfl, distortedExtremalKerrB_eq_Bh a₀ N q' r y, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold weylErnstA; rw [hX1, hC1]; dsimp [A₂, dA]; ring
    · rw [distortedExtremalKerrB_eq_Bh, hX1, hC1, hS1]; dsimp [B₂, dB]; ring
    · unfold weylErnstCt; rw [hX1, hC1, hS1]; dsimp [Ct₂, dCt]; ring
    · unfold weylErnstDt; rw [hdEP4_eq r, hdEPm4_eq r, hX1]; dsimp [Dt₂, dDt]; ring
  let Num03_2 : ℝ → ℝ := fun r => a₀ * (4 * a₀ * EU₂ r * Ct₂ r + r * Dt₂ r)
  let dNum03 : ℝ → ℝ := fun r =>
    a₀ * (4 * a₀ * (dEU r * Ct₂ r + (EU₂ r + r ^ m * dEU r) * dCt r) + r * dDt r)
  let Q03 : ℝ → ℝ := fun r => dNum03 r * (EU₂ r * B₂ r) - Num03_2 r * dDen r
  let Num33_2 : ℝ → ℝ := fun r =>
    r ^ 2 * Dt₂ r - 4 * a₀ ^ 2 * (EU₂ r) ^ 2 * A₂ r + 8 * a₀ * r * EU₂ r * Ct₂ r
  let dNum33 : ℝ → ℝ := fun r =>
    r ^ 2 * dDt r - 4 * a₀ ^ 2 * (dEU_sq r * A₂ r + ((EU₂ r) ^ 2 + r ^ m * dEU_sq r) * dA r) +
      8 * a₀ * r * (dEU r * Ct₂ r + (EU₂ r + r ^ m * dEU r) * dCt r)
  let Q33 : ℝ → ℝ := fun r => dNum33 r * (EU₂ r * B₂ r) - Num33_2 r * dDen r
  let DenProd : ℝ → ℝ := fun r =>
    ((EU₂ r + r ^ m * dEU r) * (B₂ r + r ^ m * dB r)) * (EU₂ r * B₂ r)
  have hQ03_c : Continuous Q03 := by
    dsimp [Q03, dNum03, Num03_2, dDen, EU₂, Ct₂, Dt₂, B₂, X₂, C₂, S₂,
      dCt, dDt, dB, dX, dC, dS, dEU, dEP2, dEPm2, dEP4, dEPm4]
    fun_prop
  have hQ33_c : Continuous Q33 := by
    dsimp [Q33, dNum33, Num33_2, dEU_sq, dDen, EU₂, A₂, B₂, Ct₂, Dt₂, X₂, C₂, S₂,
      dA, dB, dCt, dDt, dX, dC, dS, dEU, dEP2, dEPm2, dEP4, dEPm4]
    fun_prop
  have hDenProd_c : Continuous DenProd := by
    dsimp [DenProd, EU₂, B₂, X₂, C₂, S₂, dEU, dB, dX, dC, dS, dEP2, dEPm2]
    fun_prop
  have hX₂0 : X₂ 0 = 0 := by dsimp [X₂]; rw [hSig₂0]; ring
  have hC₂0 : C₂ 0 = a₀ := by dsimp [C₂]; rw [hPhi₂0]; simp; ring
  have hS₂0 : S₂ 0 = 0 := by dsimp [S₂]; rw [hPhi₂0]; simp
  have hEU₂0 : EU₂ 0 = 1 := by dsimp [EU₂]; rw [hU₂0]; simp
  have hB₂0 : B₂ 0 = a₀ ^ 2 * (y ^ 2 + 1) := by
    dsimp [B₂]; rw [hX₂0, hC₂0, hS₂0]; ring
  have hDenProd0 : DenProd 0 = a₀ ^ 4 * (y ^ 2 + 1) ^ 2 := by
    dsimp [DenProd]; rw [hr0_pow, hEU₂0, hB₂0]; ring
  have hDenProd_ne0 : DenProd 0 ≠ 0 := by
    rw [hDenProd0]; exact mul_ne_zero (pow_ne_zero 4 ha_ne) (pow_ne_zero 2 hy2p1)
  have hB1_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), B₂ r + r ^ m * dB r ≠ 0 := by
    have hc : Continuous (fun r => B₂ r + r ^ m * dB r) := by
      dsimp [B₂, X₂, C₂, S₂, dB, dX, dC, dS, dEP2, dEPm2]; fun_prop
    have h0 : B₂ 0 + (0 : ℝ) ^ m * dB 0 ≠ 0 := by
      rw [hr0_pow, hB₂0]; simp [ha_ne, hy2p1]
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne h0)
  have hB2_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), B₂ r ≠ 0 := by
    have hc : Continuous B₂ := by dsimp [B₂, X₂, C₂, S₂]; fun_prop
    have h0 : B₂ 0 ≠ 0 := by rw [hB₂0]; exact mul_ne_zero (pow_ne_zero 2 ha_ne) hy2p1
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne h0)
  constructor
  · have hq : Tendsto (fun r => Q03 r / DenProd r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q03 0 / DenProd 0)) :=
      ((hQ03_c.continuousAt.div hDenProd_c.continuousAt hDenProd_ne0).tendsto).mono_left
        nhdsWithin_le_nhds
    have hv : Q03 0 / DenProd 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 3 := by
      simp only [dekSingleUnpulledLim, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hDenProd0]
      dsimp [Q03, dNum03, Num03_2, dDen, Ct₂, Dt₂, dCt, dDt, dB, dX, dC, dS]
      rw [hr0_pow, hEU₂0, hB₂0, hX₂0, hC₂0, hS₂0, hPhi₂0, hdEU0, hdEP2_0, hdEPm2_0, hdEP4_0,
        hdEPm4_0, hremSig0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hB1_ev, hB2_ev] with r hr_mem hB1 hB2
    have hr : r ≠ 0 := hr_mem
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr
    have heu1 : EU₂ r + r ^ m * dEU r ≠ 0 := by rw [← hdEU_eq r]; exact Real.exp_ne_zero _
    have heu2 : EU₂ r ≠ 0 := Real.exp_ne_zero _
    have he1 := (distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y 0)).2.2.2.1
    have he2 := (distortedExtremalKerrMetric4_entries a₀ N q' (mkVec4 0 r y 0)).2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he2
    have hh1 : dekF03Red a₀ N q r y / dekDen a₀ N q r y =
        (Num03_2 r + r ^ m * dNum03 r) / ((EU₂ r + r ^ m * dEU r) * (B₂ r + r ^ m * dB r)) := by
      apply mul_left_cancel₀ hr
      have hmul : r * (dekF03Red a₀ N q r y / dekDen a₀ N q r y) =
          distortedExtremalKerrMetric4 a₀ N q (mkVec4 0 r y 0) 0 3 := by
        have h03_def : distortedExtremalKerrMetric4 a₀ N q (mkVec4 0 r y 0) 0 3 =
            dekF03 a₀ N q r y / dekDen a₀ N q r y := rfl
        rw [h03_def, dekF03_eq_r_mul_dekF03Red, mul_div_assoc]
      rw [hmul, he1, hdEU_eq r, (hABCD_eq r).2.2.2.2.2.1, (hABCD_eq r).2.2.2.2.2.2.1,
        (hABCD_eq r).2.2.2.2.2.2.2]
      dsimp only [Num03_2, dNum03, EU₂]
      rw [← mul_div_assoc]
      congr 1; ring
    have hh2 : dekF03Red a₀ N q' r y / dekDen a₀ N q' r y =
        Num03_2 r / (EU₂ r * B₂ r) := by
      apply mul_left_cancel₀ hr
      have hmul : r * (dekF03Red a₀ N q' r y / dekDen a₀ N q' r y) =
          distortedExtremalKerrMetric4 a₀ N q' (mkVec4 0 r y 0) 0 3 := by
        have h03_def : distortedExtremalKerrMetric4 a₀ N q' (mkVec4 0 r y 0) 0 3 =
            dekF03 a₀ N q' r y / dekDen a₀ N q' r y := rfl
        rw [h03_def, dekF03_eq_r_mul_dekF03Red, mul_div_assoc]
      rw [hmul, he2, (hABCD_eq r).2.1, (hABCD_eq r).2.2.1, (hABCD_eq r).2.2.2.1]
      dsimp only [Num03_2, EU₂, U₂]; ring
    change Q03 r / DenProd r =
      (dekF03Red a₀ N q r y / dekDen a₀ N q r y -
        dekF03Red a₀ N q' r y / dekDen a₀ N q' r y) / r ^ m
    rw [hh1, hh2, div_sub_div _ _ (mul_ne_zero heu1 hB1) (mul_ne_zero heu2 hB2)]
    have hnum : (Num03_2 r + r ^ m * dNum03 r) * (EU₂ r * B₂ r) -
        (EU₂ r + r ^ m * dEU r) * (B₂ r + r ^ m * dB r) * Num03_2 r = r ^ m * Q03 r := by
      dsimp [Q03, dDen]; ring
    rw [hnum]; dsimp [DenProd]; field_simp [heu1, hB1, heu2, hB2, hrm]
  · have hq : Tendsto (fun r => Q33 r / DenProd r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q33 0 / DenProd 0)) :=
      ((hQ33_c.continuousAt.div hDenProd_c.continuousAt hDenProd_ne0).tendsto).mono_left
        nhdsWithin_le_nhds
    have hv : Q33 0 / DenProd 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 3 3 := by
      simp only [dekSingleUnpulledLim, Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      rw [hDenProd0]
      dsimp [Q33, dNum33, Num33_2, dEU_sq, dDen, A₂, Ct₂, Dt₂, dA, dB, dCt, dDt, dX, dC, dS]
      rw [hr0_pow, hEU₂0, hB₂0, hX₂0, hC₂0, hS₂0, hPhi₂0, hdEU0, hdEP2_0, hdEPm2_0, hdEP4_0,
        hdEPm4_0, hremSig0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hB1_ev, hB2_ev] with r hr_mem hB1 hB2
    have hr : r ≠ 0 := hr_mem
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr
    have heu1 : EU₂ r + r ^ m * dEU r ≠ 0 := by rw [← hdEU_eq r]; exact Real.exp_ne_zero _
    have heu2 : EU₂ r ≠ 0 := Real.exp_ne_zero _
    have he1 := (distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y 0)).2.2.2.2.2.2.1
    have he2 := (distortedExtremalKerrMetric4_entries a₀ N q' (mkVec4 0 r y 0)).2.2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he2
    have hh1 : dekF33 a₀ N q r y / dekDen a₀ N q r y =
        (Num33_2 r + r ^ m * dNum33 r) / ((EU₂ r + r ^ m * dEU r) * (B₂ r + r ^ m * dB r)) := by
      have h33_def : distortedExtremalKerrMetric4 a₀ N q (mkVec4 0 r y 0) 3 3 =
          dekF33 a₀ N q r y / dekDen a₀ N q r y := rfl
      rw [← h33_def, he1, hdEU_eq r, (hABCD_eq r).2.2.2.2.1, (hABCD_eq r).2.2.2.2.2.1,
        (hABCD_eq r).2.2.2.2.2.2.1, (hABCD_eq r).2.2.2.2.2.2.2]
      dsimp only [Num33_2, dNum33, dEU_sq, EU₂]
      congr 1; ring
    have hh2 : dekF33 a₀ N q' r y / dekDen a₀ N q' r y =
        Num33_2 r / (EU₂ r * B₂ r) := by
      have h33_def : distortedExtremalKerrMetric4 a₀ N q' (mkVec4 0 r y 0) 3 3 =
          dekF33 a₀ N q' r y / dekDen a₀ N q' r y := rfl
      rw [← h33_def, he2, (hABCD_eq r).1, (hABCD_eq r).2.1, (hABCD_eq r).2.2.1, (hABCD_eq r).2.2.2.1]
    change Q33 r / DenProd r =
      (dekF33 a₀ N q r y / dekDen a₀ N q r y -
        dekF33 a₀ N q' r y / dekDen a₀ N q' r y) / r ^ m
    rw [hh1, hh2, div_sub_div _ _ (mul_ne_zero heu1 hB1) (mul_ne_zero heu2 hB2)]
    have hnum : (Num33_2 r + r ^ m * dNum33 r) * (EU₂ r * B₂ r) -
        (EU₂ r + r ^ m * dEU r) * (B₂ r + r ^ m * dB r) * Num33_2 r = r ^ m * Q33 r := by
      dsimp [Q33, dDen]; ring
    rw [hnum]; dsimp [DenProd]; field_simp [heu1, hB1, heu2, hB2, hrm]
/-! ### 5. Horizon locking, oriented Jacobian fixing, and non-analytic marked non-isometry -/

private lemma mkVec4_sub_coord2_norm (v₀ r₀ y₁ y₀ φ₀ : ℝ) :
    ‖mkVec4 v₀ r₀ y₁ φ₀ - mkVec4 v₀ r₀ y₀ φ₀‖ = |y₁ - y₀| := by
  have heq : mkVec4 v₀ r₀ y₁ φ₀ - mkVec4 v₀ r₀ y₀ φ₀ = (y₁ - y₀) • basisVec4 2 := by
    ext i
    fin_cases i <;> simp [mkVec4, basisVec4_apply]
  have hnorm_b : ‖basisVec4 2‖ = 1 := by
    simp [basisVec4, PiLp.norm_single]
  rw [heq, norm_smul, Real.norm_eq_abs, hnorm_b, mul_one]

private lemma marked_isometry_horizon_point_props {a₀ : ℝ} (ha₀ : 0 < a₀)
    {N : ℕ} {q q' : ℕ → ℝ} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (hψ : IsLocalOrientedAxisymMarkedIsometry4
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q')
      horizonGeneratorVec4 horizonGeneratorVec4
      axialVec4 axialVec4 U₁ U₂ ψ) :
    (∀ x ∈ U₁,
      ((ψ x) 1) ^ 2 * (1 - ((ψ x) 2) ^ 2) = (x 1) ^ 2 * (1 - (x 2) ^ 2) ∧
      |(ψ x) 2| < 1 ∧
      0 < distortedExtremalKerrB a₀ N q' ((ψ x) 1) ((ψ x) 2)) ∧
    (∀ x ∈ U₁, x 1 = 0 → (ψ x) 1 = 0 ∧ ((ψ x) 2) ^ 2 = (x 2) ^ 2) ∧
    (∀ x ∈ U₁, x 1 = 0 → x 2 ≠ 0 →
      (ψ x) 1 = 0 ∧ (ψ x) 2 = x 2 ∧ pderiv4 1 (fun z => (ψ z) 1) x = 1) := by
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have ha4_ne : -4 * a₀ ^ 4 ≠ 0 := by
    have : 0 < a₀ ^ 4 := pow_pos ha₀ 4
    linarith
  have hgram_all : ∀ x ∈ U₁,
      ((ψ x) 1) ^ 2 * (1 - ((ψ x) 2) ^ 2) = (x 1) ^ 2 * (1 - (x 2) ^ 2) ∧
      |(ψ x) 2| < 1 ∧
      0 < distortedExtremalKerrB a₀ N q' ((ψ x) 1) ((ψ x) 2) := by
    intro x hx
    have hx_dom := hU₁ hx
    have hψ_dom := hU₂ (hψ.mapsTo hx)
    rcases marked_isometry_preserves_killing_gram hψ hx with ⟨h00, h03, h33⟩
    have hdet1 := dek_killing_gram_det a₀ N q x (ne_of_gt hx_dom.2)
    have hdet2 := dek_killing_gram_det a₀ N q' (ψ x) (ne_of_gt hψ_dom.2)
    dsimp only at hdet1 hdet2
    rw [h00, h03, h33, hdet1] at hdet2
    have hcancel : ((ψ x) 1) ^ 2 * (1 - ((ψ x) 2) ^ 2) = (x 1) ^ 2 * (1 - (x 2) ^ 2) :=
      mul_left_cancel₀ ha4_ne (by linear_combination -hdet2)
    exact ⟨hcancel, hψ_dom.1, hψ_dom.2⟩
  have hhor_sq : ∀ x ∈ U₁, x 1 = 0 → (ψ x) 1 = 0 ∧ ((ψ x) 2) ^ 2 = (x 2) ^ 2 := by
    intro x hx hx1
    rcases hgram_all x hx with ⟨hprod, hy'_abs, _⟩
    rw [hx1] at hprod
    have h1my' : 0 < 1 - ((ψ x) 2) ^ 2 := by
      have hlt := abs_lt.mp hy'_abs
      nlinarith [hlt.1, hlt.2]
    have hr'_sq : ((ψ x) 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((ψ x) 1)]
    have hr'0 : (ψ x) 1 = 0 := sq_eq_zero_iff.mp hr'_sq
    refine ⟨hr'0, ?_⟩
    have h33 := (marked_isometry_preserves_killing_gram hψ hx).2.2
    have eval33 : ∀ (N₀ : ℕ) (q₀ : ℕ → ℝ) (z : Vec4), z 1 = 0 →
        distortedExtremalKerrMetric4 a₀ N₀ q₀ z 3 3 =
          4 * a₀ ^ 2 * (1 - (z 2) ^ 2) / (1 + (z 2) ^ 2) := by
      intro N₀ q₀ z hz1
      have hdef : distortedExtremalKerrMetric4 a₀ N₀ q₀ z 3 3 =
          dekF33 a₀ N₀ q₀ (z 1) (z 2) / dekDen a₀ N₀ q₀ (z 1) (z 2) := rfl
      rw [hdef, hz1, (dek_horizon_num_den_eval a₀ N₀ q₀ (z 2)).2.1,
        (dek_horizon_num_den_eval a₀ N₀ q₀ (z 2)).2.2.1]
      have hp : 1 + (z 2) ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hp]
    rw [eval33 N q' (ψ x) hr'0, eval33 N q x hx1] at h33
    have hp1 : 1 + ((ψ x) 2) ^ 2 ≠ 0 := by positivity
    have hp2 : 1 + (x 2) ^ 2 ≠ 0 := by positivity
    have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
    have hclear : 4 * a₀ ^ 2 * (1 - ((ψ x) 2) ^ 2) * (1 + (x 2) ^ 2) =
        4 * a₀ ^ 2 * (1 - (x 2) ^ 2) * (1 + ((ψ x) 2) ^ 2) := by
      exact (div_eq_div_iff hp1 hp2).mp h33
    have hsub : 8 * a₀ ^ 2 * (((ψ x) 2) ^ 2 - (x 2) ^ 2) = 0 := by linarith
    have h8a : 8 * a₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) ha2
    linarith [(mul_eq_zero.mp hsub).resolve_left h8a]
  refine ⟨hgram_all, hhor_sq, ?_⟩
  intro x hx hx1 hy_ne
  rcases hhor_sq x hx hx1 with ⟨hr'0, hysq⟩
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    (hψ.contDiff.contDiffAt (hψ.isOpen_src.mem_nhds hx)).differentiableAt (by decide)
  have hd_coord : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => (ψ z) μ) x := fun μ =>
    (coordCLM4 μ).differentiableAt.comp x hψ_diff
  have hp_fderiv : ∀ μ ν : Fin 4, pderiv4 ν (fun z => (ψ z) μ) x =
      (fderiv ℝ ψ x (basisVec4 ν)) μ := by
    intro μ ν
    unfold pderiv4
    have hcomp : fderiv ℝ ((coordCLM4 μ) ∘ ψ) x = (coordCLM4 μ).comp (fderiv ℝ ψ x) :=
      HasFDerivAt.fderiv ((coordCLM4 μ).hasFDerivAt.comp x hψ_diff.hasFDerivAt)
    change fderiv ℝ ((coordCLM4 μ) ∘ ψ) x (basisVec4 ν) = _
    rw [hcomp]; rfl
  let σ : ℝ := (ψ x) 2 / x 2
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp [σ]; rw [div_pow, hysq, div_self (pow_ne_zero 2 hy_ne)]
  have hσ_mul : σ * x 2 = (ψ x) 2 := div_mul_cancel₀ _ hy_ne
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.isOpen_iff.mp hψ.isOpen_src x hx
  let δ : ℝ := min (ε₀ / 2) (|x 2| / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hline_mem : ∀ t : ℝ, |t| < δ → x + t • basisVec4 2 ∈ U₁ := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖x + t • basisVec4 2 - x‖ = |t| := by
      have hnb : ‖basisVec4 2‖ = 1 := by simp [basisVec4, PiLp.norm_single]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnb, mul_one]
    rw [hnorm]
    exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (by linarith))
  have hline_r0 : ∀ t : ℝ, |t| < δ → (ψ (x + t • basisVec4 2)) 1 = 0 := by
    intro t ht
    have hc1 : (x + t • basisVec4 2) 1 = 0 := by simp [basisVec4_apply, hx1]
    exact (hhor_sq _ (hline_mem t ht) hc1).1
  have hline_y : ∀ t : ℝ, |t| < δ → (ψ (x + t • basisVec4 2)) 2 = σ * (x 2 + t) := by
    intro t ht
    let q_ratio : ℝ → ℝ := fun s => (ψ (x + s • basisVec4 2)) 2 / (x 2 + s)
    have hs_ne : ∀ s ∈ Ioo (-δ) δ, x 2 + s ≠ 0 := by
      intro s hs
      have hs_abs : |s| < |x 2| / 2 := lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right _ _)
      intro hsum0
      have h1 : |s| = |x 2| := by
        have : s = -x 2 := by linarith
        rw [this, abs_neg]
      linarith [abs_pos.mpr hy_ne]
    have hq_sq : ∀ s ∈ Ioo (-δ) δ, (q_ratio s) ^ 2 = 1 := by
      intro s hs
      have hc1 : (x + s • basisVec4 2) 1 = 0 := by simp [basisVec4_apply, hx1]
      have hc2 : (x + s • basisVec4 2) 2 = x 2 + s := by simp [basisVec4_apply]
      have hsq := (hhor_sq _ (hline_mem s (abs_lt.mpr hs)) hc1).2
      rw [hc2] at hsq
      dsimp [q_ratio]
      rw [div_pow, hsq, div_self (pow_ne_zero 2 (hs_ne s hs))]
    have hq_cont : ContinuousOn q_ratio (Ioo (-δ) δ) := by
      refine ContinuousOn.div ?_ (continuous_const.add continuous_id).continuousOn hs_ne
      intro s hs
      let line : ℝ → Vec4 := fun u => x + u • basisVec4 2
      have hmem := hline_mem s (abs_lt.mpr hs)
      have hcd : ContinuousAt ψ (line s) :=
        (hψ.contDiff.contDiffAt (hψ.isOpen_src.mem_nhds hmem)).continuousAt
      have hline_c : ContinuousAt line s :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact (((coordCLM4 2).continuous.continuousAt.comp (hcd.comp hline_c)).continuousWithinAt)
    have hq0 : q_ratio 0 = σ := by simp [q_ratio, σ]
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have ht_mem : t ∈ Ioo (-δ) δ := abs_lt.mp ht
    have hconst : q_ratio t = σ := by
      by_contra hne_σ
      have hpm : q_ratio t = -σ := by
        have h1 : (q_ratio t - σ) * (q_ratio t + σ) = 0 := by
          linear_combination hq_sq t ht_mem - hσ_sq
        rcases mul_eq_zero.mp h1 with hsub | hadd
        · exact absurd (sub_eq_zero.mp hsub) hne_σ
        · linarith
      have hconn : IsConnected ((q_ratio '' Ioo (-δ) δ)) :=
        (isConnected_Ioo (by linarith : -δ < δ)).image q_ratio hq_cont
      have h0_in_img : (0 : ℝ) ∈ q_ratio '' Ioo (-δ) δ := by
        have hσ_mem : σ ∈ q_ratio '' Ioo (-δ) δ := ⟨0, h0_mem, hq0⟩
        have hmσ_mem : -σ ∈ q_ratio '' Ioo (-δ) δ := ⟨t, ht_mem, hpm⟩
        rcases le_total σ (-σ) with hle | hle
        · exact hconn.Icc_subset hσ_mem hmσ_mem ⟨by linarith, by linarith⟩
        · exact hconn.Icc_subset hmσ_mem hσ_mem ⟨by linarith, by linarith⟩
      rcases h0_in_img with ⟨s₀, hs₀, hqs₀⟩
      have h1 := hq_sq s₀ hs₀
      rw [hqs₀] at h1
      norm_num at h1
    dsimp [q_ratio] at hconst
    have hmul := congr_arg (· * (x 2 + t)) hconst
    dsimp at hmul
    rw [div_mul_cancel₀ _ (hs_ne t ht_mem)] at hmul
    linarith
  have hJ12 : pderiv4 2 (fun z => (ψ z) 1) x = 0 := by
    refine pderiv4_eq_of_hasDerivAt (hd_coord 1) ?_
    have hev : (fun t : ℝ => (ψ (x + t • basisVec4 2)) 1) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hline_r0 t ht
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hJ22 : pderiv4 2 (fun z => (ψ z) 2) x = σ := by
    refine pderiv4_eq_of_hasDerivAt (hd_coord 2) ?_
    have hev : (fun t : ℝ => (ψ (x + t • basisVec4 2)) 2) =ᶠ[𝓝 (0 : ℝ)]
        fun t => σ * (x 2 + t) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hline_y t ht
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul σ).congr_deriv
      (by simp)).congr_of_eventuallyEq hev
  have hJ11 : pderiv4 1 (fun z => (ψ z) 1) x = 1 := by
    have hpb01 := hψ.pullback_metric x hx (basisVec4 0) (basisVec4 1)
    have hk := hψ.pushforward_killing x hx
    dsimp [horizonGeneratorVec4] at hk
    rw [hk, bilinForm4_basisVec4] at hpb01
    have hG1_01 : distortedExtremalKerrMetric4 a₀ N q x 0 1 = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
      dsimp [distortedExtremalKerrMetric4, Matrix.vecHead, Matrix.vecTail]
      rw [hx1, (dek_horizon_num_den_eval a₀ N q (x 2)).2.2.2.1,
        (dek_horizon_num_den_eval a₀ N q (x 2)).2.2.1]
      have hp : 1 + (x 2) ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hp]
    have hG2_row0 :
        distortedExtremalKerrMetric4 a₀ N q' (ψ x) 0 0 = 0 ∧
        distortedExtremalKerrMetric4 a₀ N q' (ψ x) 0 1 = a₀ ^ 2 * (1 + (x 2) ^ 2) ∧
        distortedExtremalKerrMetric4 a₀ N q' (ψ x) 0 2 = 0 ∧
        distortedExtremalKerrMetric4 a₀ N q' (ψ x) 0 3 = 0 := by
      refine ⟨?_, ?_, rfl, ?_⟩
      · dsimp [distortedExtremalKerrMetric4, Matrix.vecHead, Matrix.vecTail]
        rw [hr'0, (dek_horizon_num_den_eval a₀ N q' ((ψ x) 2)).2.2.2.2, zero_div]
      · dsimp [distortedExtremalKerrMetric4, Matrix.vecHead, Matrix.vecTail]
        rw [hr'0, (dek_horizon_num_den_eval a₀ N q' ((ψ x) 2)).2.2.2.1,
          (dek_horizon_num_den_eval a₀ N q' ((ψ x) 2)).2.2.1, hysq]
        have hp : 1 + (x 2) ^ 2 ≠ 0 := by positivity
        field_simp [ha_ne, hp]
      · dsimp [distortedExtremalKerrMetric4, Matrix.vecHead, Matrix.vecTail]
        rw [dekF03_eq_r_mul_dekF03Red, hr'0, zero_mul, zero_div]
    unfold bilinForm4 at hpb01
    simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, zero_mul, add_zero] at hpb01
    rw [hG2_row0.1, hG2_row0.2.1, hG2_row0.2.2.1, hG2_row0.2.2.2, hG1_01] at hpb01
    simp only [zero_mul, zero_add, add_zero] at hpb01
    rw [hp_fderiv 1 1]
    have hpos : a₀ ^ 2 * (1 + (x 2) ^ 2) ≠ 0 :=
      ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by positivity))
    exact mul_left_cancel₀ hpos (by linarith)
  have hcol0 : ∀ μ : Fin 4, pderiv4 0 (fun z => (ψ z) μ) x = basisVec4 0 μ := by
    intro μ
    rw [hp_fderiv μ 0]
    have hk := hψ.pushforward_killing x hx
    dsimp [horizonGeneratorVec4] at hk
    rw [hk]
  have hcol3 : ∀ μ : Fin 4, pderiv4 3 (fun z => (ψ z) μ) x = basisVec4 3 μ := by
    intro μ
    rw [hp_fderiv μ 3]
    have hj := hψ.pushforward_axial x hx
    dsimp [axialVec4] at hj
    rw [hj]
  let J := Matrix.of fun μ ν : Fin 4 => pderiv4 ν (fun z => (ψ z) μ) x
  have hdet_pos : 0 < J.det := hψ.jacobian_det_pos x hx
  have hJ_det : J.det = σ := by
    have hJ_eq : J =
        !![1, J 0 1, J 0 2, 0;
           0, 1,     0,     0;
           0, J 2 1, σ,     0;
           0, J 3 1, J 3 2, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, hcol0, hcol3, basisVec4_apply, hJ11, hJ12, hJ22]
    rw [hJ_eq, Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  rw [hJ_det] at hdet_pos
  have hσ_eq1 : σ = 1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso; linarith
  have hy_eq : (ψ x) 2 = x 2 := by rw [← hσ_mul, hσ_eq1, one_mul]
  exact ⟨hr'0, hy_eq, hJ11⟩

set_option maxHeartbeats 800000 in
/-- Pairwise smooth local marked non-isometry of horizon germs differing on `Icc 2 N`:
For every `a₀ > 0`, `N ≥ 2`, distinct multipole sequences `q, q' : ℕ → ℝ` (`∃ n ∈ Icc 2 N, q n ≠ q' n`),
any horizon point `x₀ ∈ nhekHorizon4`, any open neighborhood
`U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q` of `x₀`, any open set
`U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q'`, and any map `ψ : Vec4 → Vec4`, there exists no
oriented stationary-axisymmetric marked local `C^∞` Killing-horizon isometry `ψ : U₁ → U₂` from
`distortedExtremalKerrMetric4 a₀ N q` to `distortedExtremalKerrMetric4 a₀ N q'`. -/
theorem distortedExtremalKerr_not_marked_isometric {a₀ : ℝ} (ha₀ : 0 < a₀)
    {N : ℕ} (_hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedAxisymMarkedIsometry4
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q')
        horizonGeneratorVec4 horizonGeneratorVec4
        axialVec4 axialVec4 U₁ U₂ ψ := by
  intro hψ
  let S_diff : Finset ℕ := (Finset.Icc 2 N).filter (fun n => q n ≠ q' n)
  have hS_ne : S_diff.Nonempty := by
    rcases hne with ⟨n, hn_mem, hqn⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨hn_mem, hqn⟩⟩
  let m : ℕ := S_diff.min' hS_ne
  have hm_in : m ∈ S_diff := Finset.min'_mem S_diff hS_ne
  have hm_Icc : m ∈ Finset.Icc 2 N := (Finset.mem_filter.mp hm_in).1
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm_Icc).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm_Icc).2
  have hqm_ne : q m ≠ q' m := (Finset.mem_filter.mp hm_in).2
  let Δc : ℝ := q m - q' m
  have hΔc_ne : Δc ≠ 0 := sub_ne_zero.mpr hqm_ne
  have hagree : ∀ k ∈ Finset.Icc 2 N, k < m → q k = q' k := by
    intro k hk hkm
    by_contra hqk
    have hk_in : k ∈ S_diff := Finset.mem_filter.mpr ⟨hk, hqk⟩
    exact not_le_of_gt hkm (Finset.min'_le S_diff k hk_in)
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hψ.isOpen_src x₀ hx₀_mem
  have hy₀_lt := abs_lt.mp hx₀.2
  let a_int : ℝ := max (-1 : ℝ) (x₀ 2 - ε₀ / 2)
  let b_int : ℝ := min (1 : ℝ) (x₀ 2 + ε₀ / 2)
  have hab_int : a_int < b_int := by
    dsimp [a_int, b_int]
    exact max_lt (lt_min (by norm_num) (by linarith [hy₀_lt.1]))
      (lt_min (by linarith [hy₀_lt.2]) (by linarith))
  obtain ⟨y₁, hy₁_mem, hy₁_ne0, h1my₁_ne, hpoly_ne⟩ := exists_good_horizon_y hm2 hab_int
  have hy₁_abs : |y₁| < 1 := abs_lt.mpr
    ⟨lt_of_le_of_lt (le_max_left _ _) hy₁_mem.1,
     lt_of_lt_of_le hy₁_mem.2 (min_le_left _ _)⟩
  let x₁ : Vec4 := mkVec4 (x₀ 0) 0 y₁ (x₀ 3)
  have hx₀_eq : x₀ = mkVec4 (x₀ 0) 0 (x₀ 2) (x₀ 3) := by
    ext i; fin_cases i <;> simp [mkVec4, hx₀.1]
  have hx₁_mem : x₁ ∈ U₁ := by
    apply hball₀
    rw [Metric.mem_ball, dist_eq_norm]
    conv_lhs => rw [hx₀_eq]
    dsimp [x₁]
    rw [mkVec4_sub_coord2_norm]
    have h1 : x₀ 2 - ε₀ / 2 < y₁ := lt_of_le_of_lt (le_max_right _ _) hy₁_mem.1
    have h2 : y₁ < x₀ 2 + ε₀ / 2 := lt_of_lt_of_le hy₁_mem.2 (min_le_right _ _)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hprops := marked_isometry_horizon_point_props ha₀ hU₁ hU₂ hψ
  rcases hprops.2.2 x₁ hx₁_mem rfl hy₁_ne0 with ⟨hψx₁_1, hψx₁_2, hdψx₁_1⟩
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hψ.isOpen_src x₁ hx₁_mem
  let γ : ℝ → Vec4 := fun r => x₁ + r • basisVec4 1
  have hγ_eq : ∀ r : ℝ, γ r = mkVec4 (x₀ 0) r y₁ (x₀ 3) := by
    intro r; ext i; fin_cases i <;> simp [γ, x₁, mkVec4, basisVec4_apply]
  have hγ0 : γ 0 = x₁ := by simp [γ]
  have hγ_mem : ∀ r : ℝ, |r| < δ₁ → γ r ∈ U₁ := by
    intro r hr
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm]
    have hnb : ‖basisVec4 1‖ = 1 := by simp [basisVec4, PiLp.norm_single]
    dsimp [γ]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnb, mul_one]
    exact hr
  let r_tilde : ℝ → ℝ := fun r => (ψ (γ r)) 1
  let y_tilde : ℝ → ℝ := fun r => (ψ (γ r)) 2
  have hr_tilde0 : r_tilde 0 = 0 := by dsimp [r_tilde]; rw [hγ0]; exact hψx₁_1
  have hy_tilde0 : y_tilde 0 = y₁ := by dsimp [y_tilde]; rw [hγ0]; exact hψx₁_2
  have hψ_diff1 : DifferentiableAt ℝ ψ x₁ :=
    (hψ.contDiff.contDiffAt (hψ.isOpen_src.mem_nhds hx₁_mem)).differentiableAt (by decide)
  have hr_tilde_hd : HasDerivAt r_tilde 1 0 := by
    have hf1 : DifferentiableAt ℝ (fun z => (ψ z) 1) x₁ :=
      (coordCLM4 1).differentiableAt.comp x₁ hψ_diff1
    have hline := hasDerivAt_line_pderiv4 hf1 1
    simpa [r_tilde, γ, hdψx₁_1] using hline
  have hy_tilde_cont : ContinuousAt y_tilde 0 := by
    have hγ_c : ContinuousAt γ 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hψ_c : ContinuousAt ψ (γ 0) := by rw [hγ0]; exact hψ_diff1.continuousAt
    exact (coordCLM4 2).continuous.continuousAt.comp (ContinuousAt.comp hψ_c hγ_c)
  let S : ℝ → ℝ := dslope r_tilde 0
  have hS0 : S 0 = 1 := by
    dsimp [S]; rw [dslope_same, hr_tilde_hd.deriv]
  have hS_cont : ContinuousAt S 0 :=
    continuousAt_dslope_same.mpr hr_tilde_hd.differentiableAt
  have hrS_eq : ∀ r : ℝ, r * S r = r_tilde r := by
    intro r
    have h := sub_smul_dslope r_tilde 0 r
    simpa [S, hr_tilde0, smul_eq_mul] using h
  have hS_tend : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    rw [← hS0]; exact hS_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hy_tend : Tendsto y_tilde (𝓝[≠] (0 : ℝ)) (𝓝 y₁) := by
    rw [← hy_tilde0]; exact hy_tilde_cont.tendsto.mono_left nhdsWithin_le_nhds
  let A₁ : ℝ → ℝ := fun r => (S r + 1) * (1 - (y_tilde r) ^ 2)
  let B₁ : ℝ → ℝ := fun r => -(y_tilde r + y₁)
  have hA₁_tend : Tendsto A₁ (𝓝[≠] (0 : ℝ)) (𝓝 (2 * (1 - y₁ ^ 2))) := by
    dsimp [A₁]
    have h1 : Tendsto (fun r => S r + 1) (𝓝[≠] (0 : ℝ)) (𝓝 (1 + 1)) :=
      hS_tend.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Tendsto (fun r => 1 - (y_tilde r) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 - y₁ ^ 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hy_tend.pow 2)
    convert h1.mul h2 using 2; norm_num
  have hB₁_tend : Tendsto B₁ (𝓝[≠] (0 : ℝ)) (𝓝 (-2 * y₁)) := by
    dsimp [B₁]
    have h : Tendsto (fun r => -(y_tilde r + y₁)) (𝓝[≠] (0 : ℝ)) (𝓝 (-(y₁ + y₁))) :=
      (hy_tend.add (tendsto_const_nhds (x := y₁))).neg
    convert h using 2; ring
  have heq1_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      A₁ r * (S r - 1) + B₁ r * (y_tilde r - y₁) = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos)] with r hr_mem hr_ball
    have hr : r ≠ 0 := hr_mem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr_ball
    have hprod := (hprops.1 (γ r) (hγ_mem r hr_ball)).1
    have hγ1 : (γ r) 1 = r := by rw [hγ_eq r]; rfl
    have hγ2 : (γ r) 2 = y₁ := by rw [hγ_eq r]; rfl
    change (r_tilde r) ^ 2 * (1 - (y_tilde r) ^ 2) = ((γ r) 1) ^ 2 * (1 - ((γ r) 2) ^ 2) at hprod
    rw [← hrS_eq r, hγ1, hγ2] at hprod
    have hcancel : (S r) ^ 2 * (1 - (y_tilde r) ^ 2) = 1 - y₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr)
      linarith
    dsimp [A₁, B₁]
    linear_combination hcancel
  let N₃₃ := dekF33 a₀ N q'
  let N₀₃ := dekF03Red a₀ N q'
  let D₂ := dekDen a₀ N q'
  have hN₃₃_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry N₃₃) := contDiff_dekF33_2d a₀ N q'
  have hN₀₃_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry N₀₃) := contDiff_dekF03Red_2d a₀ N q'
  have hD₂_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry D₂) := contDiff_dekDen a₀ N q'
  have hD₂_0y₁ : D₂ 0 y₁ ≠ 0 := by
    dsimp [D₂]; rw [(dek_horizon_num_den_eval a₀ N q' y₁).2.2.1]
    exact ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by positivity))
  have hr_tend0 : Tendsto (fun r : ℝ => r) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hr_tilde_tend : Tendsto r_tilde (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hr_tend0.mul hS_tend
    rw [zero_mul] at h
    exact h.congr hrS_eq
  have hD₂_rt_tend : Tendsto (fun r => D₂ (r_tilde r) (y_tilde r))
      (𝓝[≠] (0 : ℝ)) (𝓝 (D₂ 0 y₁)) :=
    (hD₂_cd.continuous.continuousAt.tendsto).comp (hr_tilde_tend.prodMk_nhds hy_tend)
  have hD₂_r_tend : Tendsto (fun r => D₂ r y₁) (𝓝[≠] (0 : ℝ)) (𝓝 (D₂ 0 y₁)) :=
    (hD₂_cd.continuous.continuousAt.tendsto).comp
      (hr_tend0.prodMk_nhds (tendsto_const_nhds (x := y₁)))
  have hD₂_rt_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), D₂ (r_tilde r) (y_tilde r) ≠ 0 :=
    hD₂_rt_tend.eventually_ne hD₂_0y₁
  have hD₂_r_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), D₂ r y₁ ≠ 0 :=
    hD₂_r_tend.eventually_ne hD₂_0y₁
  let A₃ : ℝ → ℝ := fun r => r * quotSlopeR N₃₃ D₂ (r_tilde r) r (y_tilde r) y₁
  let B₃ : ℝ → ℝ := fun r => quotSlopeY N₃₃ D₂ (r_tilde r) r (y_tilde r) y₁
  have hqR_tend : ∀ {Nf : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Nf) →
      Tendsto (fun r => quotSlopeR Nf D₂ (r_tilde r) r (y_tilde r) y₁)
        (𝓝[≠] (0 : ℝ)) (𝓝 (quotSlopeR Nf D₂ 0 0 y₁ y₁)) := by
    intro Nf hNf
    unfold quotSlopeR
    have hs1N := ((continuous_segSlope1 hNf).continuousAt.tendsto).comp
      ((hr_tilde_tend.prodMk_nhds hr_tend0).prodMk_nhds hy_tend)
    have hs1D := ((continuous_segSlope1 hD₂_cd).continuousAt.tendsto).comp
      ((hr_tilde_tend.prodMk_nhds hr_tend0).prodMk_nhds hy_tend)
    have hN2 := (hNf.continuous.continuousAt.tendsto).comp
      (hr_tend0.prodMk_nhds (tendsto_const_nhds (x := y₁)))
    exact ((hs1N.mul hD₂_r_tend).sub (hN2.mul hs1D)).div
      (hD₂_rt_tend.mul hD₂_r_tend) (mul_ne_zero hD₂_0y₁ hD₂_0y₁)
  have hqY_tend : ∀ {Nf : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Nf) →
      Tendsto (fun r => quotSlopeY Nf D₂ (r_tilde r) r (y_tilde r) y₁)
        (𝓝[≠] (0 : ℝ)) (𝓝 (quotSlopeY Nf D₂ 0 0 y₁ y₁)) := by
    intro Nf hNf
    unfold quotSlopeY
    have hs2N := ((continuous_segSlope2 hNf).continuousAt.tendsto).comp
      (hr_tend0.prodMk_nhds (hy_tend.prodMk_nhds (tendsto_const_nhds (x := y₁))))
    have hs2D := ((continuous_segSlope2 hD₂_cd).continuousAt.tendsto).comp
      (hr_tend0.prodMk_nhds (hy_tend.prodMk_nhds (tendsto_const_nhds (x := y₁))))
    have hN2 := (hNf.continuous.continuousAt.tendsto).comp
      (hr_tend0.prodMk_nhds (tendsto_const_nhds (x := y₁)))
    exact ((hs2N.mul hD₂_r_tend).sub (hN2.mul hs2D)).div
      (hD₂_rt_tend.mul hD₂_r_tend) (mul_ne_zero hD₂_0y₁ hD₂_0y₁)
  have hA₃_tend : Tendsto A₃ (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [A₃] using hr_tend0.mul (hqR_tend hN₃₃_cd)
  let b_lim : ℝ := -16 * a₀ ^ 2 * y₁ / (1 + y₁ ^ 2) ^ 2
  have hB₃_tend : Tendsto B₃ (𝓝[≠] (0 : ℝ)) (𝓝 b_lim) := by
    have h := hqY_tend hN₃₃_cd
    rwa [(quotSlopeY_dek_at_zero ha₀ N q' y₁).1] at h
  let u₀ := Δc * legendreP m y₁
  let p₀ := Δc * legendreP (m - 1) y₁
  let s₀ := Δc * (y₁ * legendreP (m - 1) y₁ - legendreP (m - 2) y₁)
  let Δ₃₃ := dekSingleUnpulledLim a₀ y₁ u₀ p₀ s₀ 3 3
  let Δ₀₃ := dekSingleUnpulledLim a₀ y₁ u₀ p₀ s₀ 0 3
  rcases tendsto_dek_pair_diff_H03_K33 ha₀ hm2 hmN hagree y₁ hy₁_abs with
    ⟨htend_H03, htend_K33⟩
  let dK : ℝ → ℝ := fun r =>
    (dekF33 a₀ N q r y₁ / dekDen a₀ N q r y₁ - N₃₃ r y₁ / D₂ r y₁) / r ^ m
  let dH : ℝ → ℝ := fun r =>
    (dekF03Red a₀ N q r y₁ / dekDen a₀ N q r y₁ - N₀₃ r y₁ / D₂ r y₁) / r ^ m
  have hdK_tend : Tendsto dK (𝓝[≠] (0 : ℝ)) (𝓝 Δ₃₃) := htend_K33
  have hdH_tend : Tendsto dH (𝓝[≠] (0 : ℝ)) (𝓝 Δ₀₃) := htend_H03
  have heq3_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      A₃ r * ((S r - 1) / r ^ m) + B₃ r * ((y_tilde r - y₁) / r ^ m) = dK r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos),
      hD₂_rt_ev, hD₂_r_ev] with r hr_mem hr_ball hDrt hDr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr_ball
    have h33 := (marked_isometry_preserves_killing_gram hψ (hγ_mem r hr_ball)).2.2
    have hLHS : distortedExtremalKerrMetric4 a₀ N q' (ψ (γ r)) 3 3 =
        N₃₃ (r_tilde r) (y_tilde r) / D₂ (r_tilde r) (y_tilde r) := rfl
    have hRHS : distortedExtremalKerrMetric4 a₀ N q (γ r) 3 3 =
        dekF33 a₀ N q r y₁ / dekDen a₀ N q r y₁ := by
      rw [hγ_eq r]; rfl
    rw [hLHS, hRHS] at h33
    have hdecomp := quot_sub_linear_decomp hN₃₃_cd hD₂_cd hDrt hDr
    have hr_sub : r_tilde r - r = r * (S r - 1) := by rw [← hrS_eq r]; ring
    rw [h33, hr_sub] at hdecomp
    dsimp only [A₃, B₃, dK, N₃₃]
    rw [hdecomp]
    ring
  let det2 : ℝ → ℝ := fun r => A₁ r * B₃ r - B₁ r * A₃ r
  let det2_lim : ℝ := 2 * (1 - y₁ ^ 2) * b_lim
  have hdet2_tend : Tendsto det2 (𝓝[≠] (0 : ℝ)) (𝓝 det2_lim) := by
    dsimp [det2]
    have h := (hA₁_tend.mul hB₃_tend).sub (hB₁_tend.mul hA₃_tend)
    simpa [det2_lim] using h
  have hb_lim_ne : b_lim ≠ 0 := by
    dsimp [b_lim]
    have hnum : -16 * a₀ ^ 2 * y₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (sq_pos_of_pos ha₀))) hy₁_ne0
    exact div_ne_zero hnum (pow_ne_zero 2 (by positivity))
  have hdet2_ne : det2_lim ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1my₁_ne) hb_lim_ne
  have hdet2_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), det2 r ≠ 0 :=
    hdet2_tend.eventually_ne hdet2_ne
  let η_lim : ℝ := Δ₃₃ / b_lim
  let σ_lim : ℝ := (y₁ / (1 - y₁ ^ 2)) * η_lim
  have hσ_tend : Tendsto (fun r => (S r - 1) / r ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 σ_lim) := by
    have hfn : Tendsto (fun r => (-B₁ r * dK r) / det2 r) (𝓝[≠] (0 : ℝ))
        (𝓝 ((2 * y₁ * Δ₃₃) / det2_lim)) := by
      convert (hB₁_tend.neg.mul hdK_tend).div hdet2_tend hdet2_ne using 2; ring
    have hval : (2 * y₁ * Δ₃₃) / det2_lim = σ_lim := by
      dsimp [det2_lim, σ_lim, η_lim]
      field_simp [h1my₁_ne, hb_lim_ne]
    rw [hval] at hfn
    refine hfn.congr' ?_
    filter_upwards [heq1_ev, heq3_ev, hdet2_ev] with r heq1 heq3 hdet
    have heq1_div : A₁ r * ((S r - 1) / r ^ m) + B₁ r * ((y_tilde r - y₁) / r ^ m) = 0 := by
      calc
        A₁ r * ((S r - 1) / r ^ m) + B₁ r * ((y_tilde r - y₁) / r ^ m)
          = (A₁ r * (S r - 1) + B₁ r * (y_tilde r - y₁)) / r ^ m := by ring
        _ = 0 := by rw [heq1, zero_div]
    apply mul_left_cancel₀ hdet
    rw [mul_div_cancel₀ _ hdet]
    dsimp only [det2]
    linear_combination -B₃ r * heq1_div + B₁ r * heq3
  have hη_tend : Tendsto (fun r => (y_tilde r - y₁) / r ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 η_lim) := by
    have hfn : Tendsto (fun r => (A₁ r * dK r) / det2 r) (𝓝[≠] (0 : ℝ))
        (𝓝 ((2 * (1 - y₁ ^ 2) * Δ₃₃) / det2_lim)) :=
      (hA₁_tend.mul hdK_tend).div hdet2_tend hdet2_ne
    have hval : (2 * (1 - y₁ ^ 2) * Δ₃₃) / det2_lim = η_lim := by
      dsimp [det2_lim, η_lim]
      field_simp [h1my₁_ne, hb_lim_ne]
    rw [hval] at hfn
    refine hfn.congr' ?_
    filter_upwards [heq1_ev, heq3_ev, hdet2_ev] with r heq1 heq3 hdet
    have heq1_div : A₁ r * ((S r - 1) / r ^ m) + B₁ r * ((y_tilde r - y₁) / r ^ m) = 0 := by
      calc
        A₁ r * ((S r - 1) / r ^ m) + B₁ r * ((y_tilde r - y₁) / r ^ m)
          = (A₁ r * (S r - 1) + B₁ r * (y_tilde r - y₁)) / r ^ m := by ring
        _ = 0 := by rw [heq1, zero_div]
    apply mul_left_cancel₀ hdet
    rw [mul_div_cancel₀ _ hdet]
    dsimp only [det2]
    linear_combination -A₁ r * heq3 + A₃ r * heq1_div
  let H₂ : ℝ → ℝ → ℝ := fun r y => N₀₃ r y / D₂ r y
  let A₂ : ℝ → ℝ := fun r =>
    H₂ (r_tilde r) (y_tilde r) + r * quotSlopeR N₀₃ D₂ (r_tilde r) r (y_tilde r) y₁
  let B₂ : ℝ → ℝ := fun r => quotSlopeY N₀₃ D₂ (r_tilde r) r (y_tilde r) y₁
  have hH₂_rt_tend : Tendsto (fun r => H₂ (r_tilde r) (y_tilde r))
      (𝓝[≠] (0 : ℝ)) (𝓝 (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2))) := by
    dsimp only [H₂]
    have hN : Tendsto (fun r => N₀₃ (r_tilde r) (y_tilde r))
        (𝓝[≠] (0 : ℝ)) (𝓝 (N₀₃ 0 y₁)) := by
      change Tendsto ((Function.uncurry N₀₃) ∘ fun r => (r_tilde r, y_tilde r))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((Function.uncurry N₀₃) (0, y₁)))
      exact (hN₀₃_cd.continuous.continuousAt.tendsto).comp
        (hr_tilde_tend.prodMk_nhds hy_tend)
    have h : Tendsto (fun r => N₀₃ (r_tilde r) (y_tilde r) / D₂ (r_tilde r) (y_tilde r))
        (𝓝[≠] (0 : ℝ)) (𝓝 (N₀₃ 0 y₁ / D₂ 0 y₁)) :=
      hN.div hD₂_rt_tend hD₂_0y₁
    have hv : N₀₃ 0 y₁ / D₂ 0 y₁ = 4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) := by
      dsimp [N₀₃, D₂]
      rw [(dek_horizon_num_den_eval a₀ N q' y₁).1,
        (dek_horizon_num_den_eval a₀ N q' y₁).2.2.1]
      have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
      have h1p : 1 + y₁ ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, h1p]
    rwa [hv] at h
  have hA₂_tend : Tendsto A₂ (𝓝[≠] (0 : ℝ)) (𝓝 (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2))) := by
    dsimp [A₂]
    have h := hH₂_rt_tend.add (hr_tend0.mul (hqR_tend hN₀₃_cd))
    simpa using h
  have hB₂_tend : Tendsto B₂ (𝓝[≠] (0 : ℝ)) (𝓝 b_lim) := by
    have h := hqY_tend hN₀₃_cd
    rwa [(quotSlopeY_dek_at_zero ha₀ N q' y₁).2] at h
  have heq2_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      A₂ r * ((S r - 1) / r ^ m) + B₂ r * ((y_tilde r - y₁) / r ^ m) = dH r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos),
      hD₂_rt_ev, hD₂_r_ev] with r hr_mem hr_ball hDrt hDr
    have hr : r ≠ 0 := hr_mem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr_ball
    have h03 := (marked_isometry_preserves_killing_gram hψ (hγ_mem r hr_ball)).2.1
    have hLHS : distortedExtremalKerrMetric4 a₀ N q' (ψ (γ r)) 0 3 =
        r_tilde r * H₂ (r_tilde r) (y_tilde r) := by
      have hdef : distortedExtremalKerrMetric4 a₀ N q' (ψ (γ r)) 0 3 =
          dekF03 a₀ N q' (r_tilde r) (y_tilde r) / dekDen a₀ N q' (r_tilde r) (y_tilde r) := rfl
      rw [hdef, dekF03_eq_r_mul_dekF03Red, mul_div_assoc]
    have hRHS : distortedExtremalKerrMetric4 a₀ N q (γ r) 0 3 =
        r * (dekF03Red a₀ N q r y₁ / dekDen a₀ N q r y₁) := by
      rw [hγ_eq r]
      have hdef : distortedExtremalKerrMetric4 a₀ N q (mkVec4 (x₀ 0) r y₁ (x₀ 3)) 0 3 =
          dekF03 a₀ N q r y₁ / dekDen a₀ N q r y₁ := rfl
      rw [hdef, dekF03_eq_r_mul_dekF03Red, mul_div_assoc]
    rw [hLHS, hRHS, ← hrS_eq r] at h03
    have hSH : S r * H₂ (r * S r) (y_tilde r) =
        dekF03Red a₀ N q r y₁ / dekDen a₀ N q r y₁ :=
      mul_left_cancel₀ hr (by linarith)
    have hdecomp := quot_sub_linear_decomp hN₀₃_cd hD₂_cd hDrt hDr
    change H₂ (r_tilde r) (y_tilde r) - H₂ r y₁ = _ at hdecomp
    have hr_sub : r_tilde r - r = r * (S r - 1) := by rw [← hrS_eq r]; ring
    rw [hr_sub] at hdecomp
    have hSH_sub : dekF03Red a₀ N q r y₁ / dekDen a₀ N q r y₁ - H₂ r y₁ =
        A₂ r * (S r - 1) + B₂ r * (y_tilde r - y₁) := by
      rw [← hSH, hrS_eq r]
      dsimp only [A₂, B₂]
      linear_combination hdecomp
    dsimp only [dH, H₂] at hSH_sub ⊢
    rw [hSH_sub]
    ring
  have hLHS_lim : Tendsto
      (fun r => A₂ r * ((S r - 1) / r ^ m) + B₂ r * ((y_tilde r - y₁) / r ^ m))
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2)) * σ_lim + b_lim * η_lim)) :=
    (hA₂_tend.mul hσ_tend).add (hB₂_tend.mul hη_tend)
  have hRHS_lim : Tendsto
      (fun r => A₂ r * ((S r - 1) / r ^ m) + B₂ r * ((y_tilde r - y₁) / r ^ m))
      (𝓝[≠] (0 : ℝ)) (𝓝 Δ₀₃) :=
    hdH_tend.congr' (heq2_ev.mono fun _ hr => hr.symm)
  have hlim_eq :
      (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2)) * σ_lim + b_lim * η_lim = Δ₀₃ :=
    tendsto_nhds_unique hLHS_lim hRHS_lim
  have hrel : Δ₀₃ - ((3 - y₁ ^ 2) / 4) * Δ₃₃ = 0 := by
    have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
    have h1p : 1 + y₁ ^ 2 ≠ 0 := by positivity
    have hcalc : (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2)) * σ_lim + b_lim * η_lim =
        ((3 - y₁ ^ 2) / 4) * Δ₃₃ := by
      dsimp [σ_lim, η_lim, b_lim]
      field_simp [ha_ne, h1p, h1my₁_ne, hy₁_ne0]
      ring
    linarith
  have hpoly_zero := dekNonIsomPoly_eval_eq a₀ Δc y₁ m
  dsimp only at hpoly_zero
  change Δ₀₃ - ((3 - y₁ ^ 2) / 4) * Δ₃₃ =
    8 * a₀ ^ 2 * Δc * (dekNonIsomPoly m).eval y₁ / (y₁ ^ 2 + 1) ^ 2 at hpoly_zero
  rw [hrel] at hpoly_zero
  have hy1p : (y₁ ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  have hnum_zero : 8 * a₀ ^ 2 * Δc * (dekNonIsomPoly m).eval y₁ = 0 := by
    have h := (div_eq_zero_iff.mp hpoly_zero.symm).resolve_right hy1p
    exact h
  have hcoeff_ne : 8 * a₀ ^ 2 * Δc ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (sq_pos_of_pos ha₀))) hΔc_ne
  exact hpoly_ne ((mul_eq_zero.mp hnum_zero).resolve_left hcoeff_ne)

end TruthMines.BlackHoleUniqueness
