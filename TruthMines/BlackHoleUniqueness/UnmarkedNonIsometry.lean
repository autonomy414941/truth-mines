module

public import TruthMines.BlackHoleUniqueness.HorizonCurvatureAndReflection

/-!
# Two-Chart `S²` Equatorial-Reflection Isometry and Unmarked `C²` Local Non-Isometry

Establishes both directions of the unmarked local `C^m` (`2 ≤ m ≤ ∞`) isometry classification for
the two-sided `C^∞(S²)` pure-vacuum distorted extremal Kerr family across all of `S²` (including
both North and South poles):

1. **Global Two-Chart `S²` Polar Equatorial-Reflection Isometry (`distortedExtremalKerrPolarMetric4_parityFlip`,
   `isLocalIsometry4_polarEquatorialReflect`)**:
   In the North and South stereographic polar charts `(v, r, X, Y)`, the chart-swapping reflection
   `(b, z) ↦ (!b, z)` (which induces `(v, r, y, φ) ↦ (v, r, -y, φ)` away from the poles and swaps
   the North pole `(true, v, r, 0, 0)` with the South pole `(false, v, r, 0, 0)`) pulls back
   `distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q)` identically to
   `distortedExtremalKerrPolarMetric4 b a₀ N q` across the entire polar domain including both poles,
   commuting with `stereoTransition4`.
2. **Unmarked `C²` Local Non-Isometry Around Every Horizon Point of `S²`
   (`distortedExtremalKerrPolarMetric4_not_oriented_unmarked_isometric`,
   `distortedExtremalKerrPolarMetric4_not_unmarked_isometric`)**:
   Without assuming Killing-field preservation, horizon preservation, coordinate fixing, or real
   analyticity, no unmarked orientation-preserving local `C^m` (`2 ≤ m ≤ ∞`) isometry on a common
   chart exists around any horizon point of `S²` when `∃ n ∈ Icc 2 N, q n ≠ q' n`, and no unmarked
   (oriented or unoriented) local `C^m` (`2 ≤ m ≤ ∞`) isometry between charts `b₁, b₂` exists around
   any horizon point of `S²` when `(∃ n ∈ Icc 2 N, q n ≠ q' n)` and
   `(∃ n ∈ Icc 2 N, q n ≠ (-1)^n * q' n)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! #### 2.3 Koszul Killing-frame locking and unmarked `C²` non-isometry on horizon domains -/

private lemma curvatureTrace4_congr_open (m : ℕ) {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ x ∈ U, g₁ x = g₂ x) {x : Vec4} (hx : x ∈ U) :
    curvatureTrace4 m g₁ x = curvatureTrace4 m g₂ x := by
  have hM : mixedRiemannMat4 g₁ x = mixedRiemannMat4 g₂ x := by
    ext ⟨α, β⟩ ⟨μ, ν⟩
    unfold mixedRiemannMat4
    rw [heq x hx]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    unfold riemann4
    have hchr : ∀ c a b : Fin 4,
        (fun z => christoffel4 g₁ z c a b) =ᶠ[𝓝 x] (fun z => christoffel4 g₂ z c a b) := by
      intro c a b
      filter_upwards [hU.mem_nhds hx] with z hz
      exact christoffel4_congr_open hU heq hz c a b
    rw [pderiv4_eq_of_eventuallyEq (hchr α ν σ) μ,
      pderiv4_eq_of_eventuallyEq (hchr α μ σ) ν]
    congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
    rw [christoffel4_congr_open hU heq hx α μ lam,
      christoffel4_congr_open hU heq hx lam ν σ,
      christoffel4_congr_open hU heq hx α ν lam,
      christoffel4_congr_open hU heq hx lam μ σ]
  unfold curvatureTrace4
  rw [hM]

private lemma solve_lin2_hom {a₁ b₁ a₂ b₂ u v : ℝ}
    (h1 : a₁ * u + b₁ * v = 0) (h2 : a₂ * u + b₂ * v = 0)
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    u = 0 ∧ v = 0 := by
  refine ⟨mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
  · linear_combination b₂ * h1 - b₁ * h2
  · linear_combination -a₂ * h1 + a₁ * h2

private lemma det_mat4_of_killing_block (J : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : J 1 0 = 0) (h20 : J 2 0 = 0) (h13 : J 1 3 = 0) (h23 : J 2 3 = 0) :
    J.det = (J 0 0 * J 3 3 - J 0 3 * J 3 0) * (J 1 1 * J 2 2 - J 1 2 * J 2 1) := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, h10, h20, h13, h23]
  ring

private lemma eq_const_on_ball_of_pderiv4_zero {F : Vec4 → ℝ} {x₁ : Vec4} {δ : ℝ}
    (hδ : 0 < δ) (hdiff : DifferentiableOn ℝ F (Metric.ball x₁ δ))
    (hpd : ∀ μ : Fin 4, ∀ w ∈ Metric.ball x₁ δ, pderiv4 μ F w = 0) :
    ∀ w ∈ Metric.ball x₁ δ, F w = F x₁ := by
  intro w hw
  refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball x₁ δ) hdiff ?_ hw
    (Metric.mem_ball_self hδ)
  intro z hz
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
  ext v
  rw [fderiv_apply_eq_sum_pderiv4]
  simp [hpd _ z hz]

private lemma dek_horizon_killing_rjet {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let G := distortedExtremalKerrMetric4 a₀ N q
    G x 0 0 = 0 ∧
    G x 0 1 = a₀ ^ 2 * (1 + y ^ 2) ∧
    G x 0 2 = 0 ∧
    G x 0 3 = 0 ∧
    G x 3 3 = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) ∧
    pderiv4 1 (fun z => G z 0 0) x = 0 ∧
    pderiv4 1 (fun z => G z 0 3) x = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) ∧
    pderiv4 1 (fun z => G z 3 3) x = 8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2 := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have hvac := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hx_dom := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx
  have hEUs0 : dekEUs N q 0 y = 1 := by unfold dekEUs; ring
  have hBs0 : dekBs a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) := by unfold dekBs; ring
  have hDen0 : dekDen a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) := by
    unfold dekDen; rw [hEUs0, hBs0]; ring
  have hDen0_ne : dekDen a₀ N q 0 y ≠ 0 := by rw [hDen0]; exact mul_ne_zero (pow_ne_zero 2 ha) h1p
  have hG00 : distortedExtremalKerrMetric4 a₀ N q x 0 0 = 0 := by
    change dekF00 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = 0
    rw [hx.1]; unfold dekF00; simp
  have hG01 : distortedExtremalKerrMetric4 a₀ N q x 0 1 = a₀ ^ 2 * (1 + y ^ 2) := by
    change dekF01 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = _
    rw [hx.1, hDen0]; unfold dekF01
    apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hG03 : distortedExtremalKerrMetric4 a₀ N q x 0 3 = 0 := by
    change dekF03 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = 0
    rw [hx.1]; unfold dekF03; simp
  have hG33 : distortedExtremalKerrMetric4 a₀ N q x 3 3 =
      4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    change dekF33 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = _
    rw [hx.1, hDen0]; unfold dekF33
    apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hsq_deriv0 : ∀ {R : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) R →
      HasDerivAt (fun t : ℝ => t ^ 2 * R t) 0 0 := fun hR => by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using hp.fun_mul (hR.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd_Den : HasDerivAt (fun t : ℝ => dekDen a₀ N q t y) (2 * a₀) 0 := by
    let rem : ℝ → ℝ := fun t =>
      1 + dekDB a₀ N q t y + dekUp N q t y * dekBs a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem := by
      have c2 : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
          ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => F t y) :=
        fun hF => hF.comp (contDiff_id.prodMk contDiff_const)
      exact (contDiff_const.add (c2 (contDiff_dekDB a₀ N q))).add
        ((c2 (contDiff_dekUp N q)).mul (c2 (contDiff_dekBs a₀ N q)))
    have heq : (fun t : ℝ => dekDen a₀ N q t y) =
        fun t : ℝ => (a₀ ^ 2 * (1 + y ^ 2) + 2 * a₀ * t) + t ^ 2 * rem t := by
      ext t; dsimp only [rem]; unfold dekDen dekEUs dekBs; ring
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (1 + y ^ 2) + 2 * a₀ * t) (2 * a₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a₀)).const_add (a₀ ^ 2 * (1 + y ^ 2))
    simpa using hlin.fun_add (hsq_deriv0 hrem_cd)
  have c1d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => F t y) :=
    fun hF => hF.comp (contDiff_id.prodMk contDiff_const)
  have hcoord1_sh : ∀ t : ℝ, (x + t • basisVec4 1) 1 = t := fun t => by
    simp [hx.1, basisVec4_apply]
  have hcoord2_sh : ∀ t : ℝ, (x + t • basisVec4 1) 2 = y := fun t => by
    simp [y, basisVec4_apply]
  have hd_G00 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 0 0) x = 0 := by
    have hdiff := ((hvac.smooth 0 0).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let num00 : ℝ → ℝ := fun t =>
      -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * t + t ^ 2) * (y ^ 2 - 1)) +
        a₀ ^ 2 * dekDDt a₀ N q t y * t ^ 2
    have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) num00 := by
      refine ((contDiff_const.mul (contDiff_const.add
        (((contDiff_const.mul contDiff_id).add (contDiff_id.pow 2)).mul contDiff_const))).add
        ((contDiff_const.mul (c1d (contDiff_dekDDt a₀ N q))).mul (contDiff_id.pow 2)))
    have hnum_hd : HasDerivAt (fun t : ℝ => t ^ 2 * num00 t) 0 0 := hsq_deriv0 hnum_cd
    have hquot : HasDerivAt (fun t : ℝ => (t ^ 2 * num00 t) / dekDen a₀ N q t y) 0 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      simp
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_zero]
    dsimp only [num00]; unfold dekF00; ring
  have hd_G03 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 0 3) x =
      4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    have hdiff := ((hvac.smooth 0 3).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let rem03 : ℝ → ℝ := fun t =>
      -a₀ * (y ^ 2 - 1) * (a₀ ^ 2 * (y ^ 2 + 7) + 4 * a₀ * t + t ^ 2) +
        a₀ * dekDDt a₀ N q t y * t ^ 2 + 4 * a₀ ^ 2 * t * dekCombCt a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem03 :=
      (((contDiff_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
        (contDiff_id.pow 2))).add
        ((contDiff_const.mul (c1d (contDiff_dekDDt a₀ N q))).mul (contDiff_id.pow 2))).add
        ((contDiff_const.mul contDiff_id).mul (c1d (contDiff_dekCombCt a₀ N q))))
    have hnum_hd : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 4 * (1 - y ^ 2) * t + t ^ 2 * rem03 t)
        (4 * a₀ ^ 4 * (1 - y ^ 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * a₀ ^ 4 * (1 - y ^ 2))).fun_add
        (hsq_deriv0 hrem_cd)
    have hquot : HasDerivAt
        (fun t : ℝ => (4 * a₀ ^ 4 * (1 - y ^ 2) * t + t ^ 2 * rem03 t) / dekDen a₀ N q t y)
        (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      rw [hDen0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0)]
      apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rem03]; unfold dekF03; ring
  have hd_G33 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 3 3) x =
      8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2 := by
    have hdiff := ((hvac.smooth 3 3).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let rem33 : ℝ → ℝ := fun t =>
      -(y ^ 2 - 1) * (a₀ ^ 2 * (y ^ 2 + 7) + 4 * a₀ * t + t ^ 2) +
        dekDDt a₀ N q t y * t ^ 2 -
        4 * a₀ ^ 2 * t * (dekEUs N q t y) ^ 2 * dekDA3 a₀ N q t y -
        4 * a₀ ^ 2 * dekUp N q t y * (2 + t ^ 2 * dekUp N q t y) *
          (-a₀ ^ 2 * (1 - y ^ 2) + t ^ 2) +
        8 * a₀ * t * dekCombCt a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem33 := by
      have cUp := c1d (contDiff_dekUp N q)
      have cEUs := c1d (contDiff_dekEUs N q)
      have cDA3 := c1d (contDiff_dekDA3 a₀ N q)
      have cDDt := c1d (contDiff_dekDDt a₀ N q)
      have cComb := c1d (contDiff_dekCombCt a₀ N q)
      have cid : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t) := contDiff_id
      have p1 := (contDiff_const (c := -(y ^ 2 - 1))).mul
        (((contDiff_const (c := a₀ ^ 2 * (y ^ 2 + 7))).add
          ((contDiff_const (c := 4 * a₀)).mul cid)).add (cid.pow 2))
      have p2 := cDDt.mul (cid.pow 2)
      have p3 := ((((contDiff_const (c := 4 * a₀ ^ 2)).mul cid).mul
        (cEUs.pow 2)).mul cDA3)
      have p4 := (((contDiff_const (c := 4 * a₀ ^ 2)).mul cUp).mul
        ((contDiff_const (c := (2 : ℝ))).add ((cid.pow 2).mul cUp))).mul
        ((contDiff_const (c := -a₀ ^ 2 * (1 - y ^ 2))).add (cid.pow 2))
      have p5 := ((contDiff_const (c := 8 * a₀)).mul cid).mul cComb
      exact (((p1.add p2).sub p3).sub p4).add p5
    have hnum_hd : HasDerivAt
        (fun t : ℝ => (4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t) +
          t ^ 2 * rem33 t)
        (8 * a₀ ^ 3 * (1 - y ^ 2)) 0 := by
      have hlin : HasDerivAt
          (fun t : ℝ => 4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t)
          (8 * a₀ ^ 3 * (1 - y ^ 2)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (8 * a₀ ^ 3 * (1 - y ^ 2))).const_add
          (4 * a₀ ^ 4 * (1 - y ^ 2))
      simpa using hlin.fun_add (hsq_deriv0 hrem_cd)
    have hquot : HasDerivAt
        (fun t : ℝ => ((4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t) +
          t ^ 2 * rem33 t) / dekDen a₀ N q t y)
        (8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2) 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      rw [hDen0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rem33]; unfold dekF33; ring
  exact ⟨hG00, hG01, rfl, hG03, hG33, hd_G00, hd_G03, hd_G33⟩

private lemma dek_entry_indep_v_phi (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (μ ν : Fin 4)
    {x : Vec4} (hdiff : DifferentiableAt ℝ (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x) :
    pderiv4 0 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 ∧
    pderiv4 3 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 := by
  refine ⟨pderiv4_eq_zero_of_indep hdiff fun t => ?_,
    pderiv4_eq_zero_of_indep hdiff fun t => ?_⟩ <;>
  · simp [distortedExtremalKerrMetric4, basisVec4_apply]

private lemma dek_unmarked_killing_block_zero {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    let G' := distortedExtremalKerrMetric4 a₀ N q'
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ ∧
    ∃ (x₁ : Vec4) (δ₀ : ℝ),
      0 < δ₀ ∧ x₁ ∈ nhekHorizon4 ∧ x₁ ∈ U₁ ∧ x₁ 2 ≠ 0 ∧
      Metric.ball x₁ δ₀ ⊆ U₁ ∧
      (pderiv4 1 (curvatureTrace4 2 G) x₁ * pderiv4 2 (curvatureTrace4 3 G) x₁ -
       pderiv4 2 (curvatureTrace4 2 G) x₁ * pderiv4 1 (curvatureTrace4 3 G) x₁ ≠ 0) ∧
      (∀ m : ℕ, ∀ w ∈ Metric.ball x₁ δ₀, ∀ μ : Fin 4,
        pderiv4 μ (curvatureTrace4 m G) w =
          pderiv4 1 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 1 μ +
          pderiv4 2 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 2 μ) ∧
      (∀ w ∈ Metric.ball x₁ δ₀,
        jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
        jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀,
        jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
          jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
        G w b c =
          jacobianMat4 ψ w 0 b * G' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
          jacobianMat4 ψ w 0 b * G' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
          jacobianMat4 ψ w 3 b * G' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
          jacobianMat4 ψ w 3 b * G' (ψ w) 3 3 * jacobianMat4 ψ w 3 c) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, (ψ w) 1 = 0 ↔ w 1 = 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, w 1 = 0 → ((ψ w) 2) ^ 2 = (w 2) ^ 2) := by
  dsimp only
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  have hψ_top : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ :=
    contDiffOn_top_of_isLocalIsometry4 hk hψ
      (fun μ ν => (hvac₁.smooth μ ν).mono hU₁)
      (fun μ ν => (hvac₂.smooth μ ν).mono hU₂)
      (fun y hy => (hvac₂.lorentzian y (hU₂ hy)).isSymm)
      (fun x hx => ne_of_lt (hvac₁.lorentzian x (hU₁ hx)).det_neg)
  refine ⟨hψ_top, ?_⟩
  -- Step 1: Pick an off-equatorial horizon point `x₁ ∈ U₁ ∩ nhekHorizon4` (`x₁ 2 ≠ 0`).
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hψ.isOpen_src x₀ hx₀_mem
  let y₁ : ℝ := if x₀ 2 = 0 then min (1 / 2 : ℝ) (ε₀ / 2) else x₀ 2
  have hy₁_ne : y₁ ≠ 0 := by
    dsimp only [y₁]; split_ifs with h0
    · exact ne_of_gt (lt_min (by norm_num) (half_pos hε₀_pos))
    · exact h0
  have hy₁_abs : |y₁| < 1 := by
    dsimp only [y₁]; split_ifs with h0
    · rw [abs_of_pos (lt_min (by norm_num) (half_pos hε₀_pos))]
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · exact hx₀.2
  let x₁ : Vec4 := mkVec4 (x₀ 0) 0 y₁ (x₀ 3)
  have hx₁_hor : x₁ ∈ nhekHorizon4 := ⟨by simp [x₁], by simpa [x₁] using hy₁_abs⟩
  have hx₁_mem : x₁ ∈ U₁ := by
    apply hball₀
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_eq : x₁ - x₀ = (y₁ - x₀ 2) • basisVec4 2 := by
      ext i; fin_cases i <;> simp [x₁, mkVec4, hx₀.1, basisVec4_apply]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
    have hnb : ‖basisVec4 2‖ = 1 := by simp [basisVec4, PiLp.norm_single]
    rw [hnb, mul_one]
    dsimp only [y₁]; split_ifs with h0
    · rw [h0, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hε₀_pos))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀_pos)
    · simp [hε₀_pos]
  -- Step 2: Curvature trace invariance `I'_m(ψ w) = I_m(w)` on `U₁`.
  have htr_cd₁ : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m G)
      (distortedExtremalKerrDomain4 a₀ N q) := fun m =>
    contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
      (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)
  have htr_cd₂ : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m G')
      (distortedExtremalKerrDomain4 a₀ N q') := fun m =>
    contDiffOn_curvatureTrace4 m hvac₂.isOpen_domain hvac₂.smooth
      (fun u hu => ne_of_lt (hvac₂.lorentzian u hu).det_neg)
  have htr_inv : ∀ m : ℕ, ∀ w ∈ U₁,
      curvatureTrace4 m G' (ψ w) = curvatureTrace4 m G w := by
    intro m w hw
    have hJ : IsUnit (jacobianMat4 ψ w).det :=
      isUnit_iff_ne_zero.mpr (hψ.jacobian_det_ne_zero w hw)
    have hG' : IsUnit (G' (ψ w)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hvac₂.lorentzian (ψ w) (hU₂ (hψ.mapsTo hw))).det_neg)
    rw [← curvatureTrace4_congr_open m hψ.isOpen_src hψ.pullback_metric hw]
    exact (curvatureTrace4_pullback_on m hψ.isOpen_src hψ.isOpen_dst hψ.mapsTo
      (hψ_top.of_le (by simp))
      (fun p r => ((hvac₂.smooth p r).mono hU₂).of_le (by simp))
      (fun y hy => (hvac₂.lorentzian y (hU₂ hy)).isSymm) hw hJ hG').symm
  -- Step 3: Nonvanishing `(r, y)`-Jacobian determinant of `(I₂, I₃)` on an open ball `W` around `x₁`.
  let detI : Vec4 → ℝ := fun w =>
    pderiv4 1 (curvatureTrace4 2 G) w * pderiv4 2 (curvatureTrace4 3 G) w -
      pderiv4 2 (curvatureTrace4 2 G) w * pderiv4 1 (curvatureTrace4 3 G) w
  let detI' : Vec4 → ℝ := fun z =>
    pderiv4 1 (curvatureTrace4 2 G') z * pderiv4 2 (curvatureTrace4 3 G') z -
      pderiv4 2 (curvatureTrace4 2 G') z * pderiv4 1 (curvatureTrace4 3 G') z
  have hdetI_x₁ : detI x₁ ≠ 0 := by
    have hjac := (dek_curvatureTrace_horizon_universal ha₀ N q hx₁_hor).2.2.2
    change detI x₁ = _ at hjac
    rw [hjac]
    have h3 : 3 - (x₁ 2) ^ 2 ≠ 0 := by
      have hlt := abs_lt.mp hy₁_abs
      have hx2 : x₁ 2 = y₁ := by simp [x₁]
      rw [hx2]; nlinarith [hlt.1, hlt.2]
    have hnum : 7776 * (x₁ 2) * (3 - (x₁ 2) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by simpa [x₁] using hy₁_ne)) h3
    exact div_ne_zero hnum (mul_ne_zero (pow_ne_zero 11 ha_ne) (pow_ne_zero 10 (by positivity)))
  have hdetI_cont : ContinuousAt detI x₁ := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) detI (distortedExtremalKerrDomain4 a₀ N q) :=
      ((contDiffOn_pderiv4_top 1 hvac₁.isOpen_domain (htr_cd₁ 2)).mul
        (contDiffOn_pderiv4_top 2 hvac₁.isOpen_domain (htr_cd₁ 3))).sub
        ((contDiffOn_pderiv4_top 2 hvac₁.isOpen_domain (htr_cd₁ 2)).mul
        (contDiffOn_pderiv4_top 1 hvac₁.isOpen_domain (htr_cd₁ 3)))
    exact (hcd.contDiffAt (hvac₁.isOpen_domain.mem_nhds (hU₁ hx₁_mem))).continuousAt
  obtain ⟨δ_raw, hδ_raw_pos, hball_raw⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hψ.isOpen_src.mem_nhds hx₁_mem) (hdetI_cont.eventually_ne hdetI_x₁))
  let δ₀ : ℝ := min δ_raw (|y₁| / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_raw_pos (half_pos (abs_pos.mpr hy₁_ne))
  let W : Set Vec4 := Metric.ball x₁ δ₀
  have hW_sub : W ⊆ U₁ := fun w hw =>
    (hball_raw (Metric.ball_subset_ball (min_le_left _ _) hw)).1
  have hW_detI : ∀ w ∈ W, detI w ≠ 0 := fun w hw =>
    (hball_raw (Metric.ball_subset_ball (min_le_left _ _) hw)).2
  have hW_y_ne : ∀ w ∈ W, w 2 ≠ 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hle : |(w - x₁) 2| ≤ ‖w - x₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - x₁) 2
    have hlt : |w 2 - y₁| < |y₁| / 2 := by
      have hx12 : (w - x₁) 2 = w 2 - y₁ := by simp [x₁]
      rw [← hx12]; exact lt_of_le_of_lt hle (lt_of_lt_of_le hw (min_le_right _ _))
    intro hw2; rw [hw2, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hy₁_ne]
  -- Chain rule for `(I₂, I₃)` on `W`
  have htr_indep₁ : ∀ m : ℕ, ∀ w ∈ U₁,
      pderiv4 0 (curvatureTrace4 m G) w = 0 ∧ pderiv4 3 (curvatureTrace4 m G) w = 0 := by
    intro m w hw
    have hd := ((htr_cd₁ m).contDiffAt (hvac₁.isOpen_domain.mem_nhds (hU₁ hw))).differentiableAt (by simp)
    have hdom := hU₁ hw
    exact ⟨pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]),
      pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])⟩
  have htr_indep₂ : ∀ m : ℕ, ∀ z ∈ U₂,
      pderiv4 0 (curvatureTrace4 m G') z = 0 ∧ pderiv4 3 (curvatureTrace4 m G') z = 0 := by
    intro m z hz
    have hd := ((htr_cd₂ m).contDiffAt (hvac₂.isOpen_domain.mem_nhds (hU₂ hz))).differentiableAt (by simp)
    have hdom := hU₂ hz
    exact ⟨pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q'
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]),
      pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q'
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])⟩
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hchain_I : ∀ m : ℕ, ∀ w ∈ W, ∀ μ : Fin 4,
      pderiv4 μ (curvatureTrace4 m G) w =
        pderiv4 1 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 1 μ +
        pderiv4 2 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 2 μ := by
    intro m w hw μ
    have hwU := hW_sub hw
    have hev : (fun z => curvatureTrace4 m G' (ψ z)) =ᶠ[𝓝 w] curvatureTrace4 m G := by
      filter_upwards [hψ.isOpen_src.mem_nhds hwU] with z hz
      exact htr_inv m z hz
    rw [← pderiv4_eq_of_eventuallyEq hev μ]
    have hd' := ((htr_cd₂ m).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hd' (hψ_diff w hwU) μ]
    simp only [Fin.sum_univ_four, (htr_indep₂ m (ψ w) (hψ.mapsTo hwU)).1,
      (htr_indep₂ m (ψ w) (hψ.mapsTo hwU)).2, zero_mul, zero_add, add_zero]
  have hdetI'_ne : ∀ w ∈ W, detI' (ψ w) ≠ 0 := by
    intro w hw
    have hmul : detI' (ψ w) *
        (jacobianMat4 ψ w 1 1 * jacobianMat4 ψ w 2 2 -
         jacobianMat4 ψ w 1 2 * jacobianMat4 ψ w 2 1) = detI w := by
      dsimp only [detI, detI']
      rw [hchain_I 2 w hw 1, hchain_I 3 w hw 2, hchain_I 2 w hw 2, hchain_I 3 w hw 1]
      ring
    intro h0; rw [h0, zero_mul] at hmul; exact hW_detI w hw hmul.symm
  have hJ_kill_zero : ∀ w ∈ W,
      jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
      jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0 := by
    intro w hw
    have hwU := hW_sub hw
    have h0 := solve_lin2_hom
      (by rw [← hchain_I 2 w hw 0, (htr_indep₁ 2 w hwU).1])
      (by rw [← hchain_I 3 w hw 0, (htr_indep₁ 3 w hwU).1])
      (hdetI'_ne w hw)
    have h3 := solve_lin2_hom
      (by rw [← hchain_I 2 w hw 3, (htr_indep₁ 2 w hwU).2])
      (by rw [← hchain_I 3 w hw 3, (htr_indep₁ 3 w hwU).2])
      (hdetI'_ne w hw)
    exact ⟨h0.1, h0.2, h3.1, h3.2⟩
  have hdetA_ne : ∀ w ∈ W,
      jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0 := by
    intro w hw
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hdet := hψ.jacobian_det_ne_zero w (hW_sub hw)
    rw [det_mat4_of_killing_block _ h10 h20 h13 h23] at hdet
    exact left_ne_zero_of_mul hdet
  -- Step 4: `(0, 3)` Killing block congruence and horizon preservation `(ψ w) 1 = 0 ↔ w 1 = 0`.
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  have hkill_pb : ∀ w ∈ W, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
      G w b c =
        jacobianMat4 ψ w 0 b * G' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 0 b * G' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
        jacobianMat4 ψ w 3 b * G' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 3 b * G' (ψ w) 3 3 * jacobianMat4 ψ w 3 c := by
    intro w hw b c hb hc
    have hpb_bc : G w b c = pullbackSym2_4 ψ G' w b c :=
      congr_fun (congr_fun (hψ.pullback_metric w (hW_sub hw)).symm b) c
    rw [hpb_bc, pullbackSym2_4_apply]
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hJb : jacobianMat4 ψ w 1 b = 0 ∧ jacobianMat4 ψ w 2 b = 0 := by
      rcases hb with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    have hJc : jacobianMat4 ψ w 1 c = 0 ∧ jacobianMat4 ψ w 2 c = 0 := by
      rcases hc with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    simp only [Fin.sum_univ_four, hJb.1, hJb.2, hJc.1, hJc.2, zero_mul, mul_zero, add_zero]
    ring
  have hhor_iff : ∀ w ∈ W, (ψ w) 1 = 0 ↔ w 1 = 0 := by
    intro w hw
    have hwU := hW_sub hw
    have h00 := hkill_pb w hw 0 0 (Or.inl rfl) (Or.inl rfl)
    have h03 := hkill_pb w hw 0 3 (Or.inl rfl) (Or.inr rfl)
    have h33 := hkill_pb w hw 3 3 (Or.inr rfl) (Or.inr rfl)
    have hsym30 := hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0
    have hdet_rel :
        G w 0 0 * G w 3 3 - (G w 0 3) ^ 2 =
          (jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
           jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0) ^ 2 *
          (G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2) := by
      rw [h00, h03, h33, hsym30]; ring
    have hkg₁ := dek_killing_gram_det a₀ N q w (ne_of_gt (hU₁ hwU).2)
    have hkg₂ := dek_killing_gram_det a₀ N q' (ψ w) (ne_of_gt (hU₂ (hψ.mapsTo hwU)).2)
    dsimp only at hkg₁ hkg₂
    change G w 0 0 * G w 3 3 - (G w 0 3) ^ 2 = _ at hkg₁
    change G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2 = _ at hkg₂
    rw [hkg₁, hkg₂] at hdet_rel
    have h1my : 0 < 1 - (w 2) ^ 2 := one_sub_sq_pos_of_mem_nhekDomain4 (hU₁ hwU).1
    have h1my' : 0 < 1 - ((ψ w) 2) ^ 2 :=
      one_sub_sq_pos_of_mem_nhekDomain4 (hU₂ (hψ.mapsTo hwU)).1
    have hA2_pos : 0 < (jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0) ^ 2 :=
      sq_pos_of_ne_zero (hdetA_ne w hw)
    have ha4_pos : 0 < 4 * a₀ ^ 4 := by positivity
    constructor <;> intro hr0
    · rw [hr0] at hdet_rel
      have hsq0 : (w 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (w 1), mul_pos ha4_pos h1my]
      exact sq_eq_zero_iff.mp hsq0
    · rw [hr0] at hdet_rel
      have hsq0 : ((ψ w) 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((ψ w) 1), mul_pos (mul_pos hA2_pos ha4_pos) h1my']
      exact sq_eq_zero_iff.mp hsq0
  have hhor_ysq : ∀ w ∈ W, w 1 = 0 → ((ψ w) 2) ^ 2 = (w 2) ^ 2 := by
    intro w hw hw1
    have hw_hor : w ∈ nhekHorizon4 := ⟨hw1, (hU₁ (hW_sub hw)).1⟩
    have hψw_hor : ψ w ∈ nhekHorizon4 :=
      ⟨(hhor_iff w hw).mpr hw1, (hU₂ (hψ.mapsTo (hW_sub hw))).1⟩
    have hK₁ := (dek_curvatureTrace_horizon_universal ha₀ N q hw_hor).2.2.1
    have hK₂ := (dek_curvatureTrace_horizon_universal ha₀ N q' hψw_hor).2.2.1
    dsimp only at hK₁ hK₂
    change (1 / 2 : ℝ) * (curvatureTrace4 2 G w) ^ 2 - curvatureTrace4 4 G w = _ at hK₁
    change (1 / 2 : ℝ) * (curvatureTrace4 2 G' (ψ w)) ^ 2 - curvatureTrace4 4 G' (ψ w) = _ at hK₂
    rw [htr_inv 2 w (hW_sub hw), htr_inv 4 w (hW_sub hw), hK₁] at hK₂
    have h1p_w : 0 < 1 + (w 2) ^ 2 := by positivity
    have h1p_ψ : 0 < 1 + ((ψ w) 2) ^ 2 := by positivity
    have hpow_eq : (1 + ((ψ w) 2) ^ 2) ^ 6 = (1 + (w 2) ^ 2) ^ 6 := by
      have ha8 : a₀ ^ 8 ≠ 0 := pow_ne_zero 8 ha_ne
      have hd1 : a₀ ^ 8 * (1 + (w 2) ^ 2) ^ 6 ≠ 0 := mul_ne_zero ha8 (ne_of_gt (pow_pos h1p_w 6))
      have hd2 : a₀ ^ 8 * (1 + ((ψ w) 2) ^ 2) ^ 6 ≠ 0 :=
        mul_ne_zero ha8 (ne_of_gt (pow_pos h1p_ψ 6))
      have hsub0 : 36 / (a₀ ^ 8 * (1 + (w 2) ^ 2) ^ 6) -
          36 / (a₀ ^ 8 * (1 + ((ψ w) 2) ^ 2) ^ 6) = 0 := sub_eq_zero.mpr hK₂
      field_simp [hd1, hd2] at hsub0
      linarith
    have hbase_eq : 1 + ((ψ w) 2) ^ 2 = 1 + (w 2) ^ 2 := by
      refine le_antisymm (not_lt.mp fun hlt => ?_) (not_lt.mp fun hlt => ?_)
      · exact ne_of_gt (pow_lt_pow_left₀ hlt (le_of_lt h1p_w) (by decide : 6 ≠ 0)) hpow_eq
      · exact ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt h1p_ψ) (by decide : 6 ≠ 0)) hpow_eq
    linarith
  exact ⟨x₁, δ₀, hδ₀_pos, hx₁_hor, hx₁_mem, by simpa [x₁] using hy₁_ne, hW_sub,
    hdetI_x₁, hchain_I, hJ_kill_zero, hdetA_ne, hkill_pb, hhor_iff, hhor_ysq⟩

private lemma dek_unmarked_killing_block_const {k : ℕ∞}
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {U₁ U₂ : Set Vec4}
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ)
    (hψ_top : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁)
    {x₁ : Vec4} {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hW_sub : Metric.ball x₁ δ₀ ⊆ U₁)
    (hJ_kill_zero : ∀ w ∈ Metric.ball x₁ δ₀,
      jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
      jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0)
    (hdetA_ne : ∀ w ∈ Metric.ball x₁ δ₀,
      jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0)
    (hkill_pb : ∀ w ∈ Metric.ball x₁ δ₀, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
      distortedExtremalKerrMetric4 a₀ N q w b c =
        jacobianMat4 ψ w 0 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 0 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
        jacobianMat4 ψ w 3 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 3 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 3 3 * jacobianMat4 ψ w 3 c)
    (hhor_iff : ∀ w ∈ Metric.ball x₁ δ₀, (ψ w) 1 = 0 ↔ w 1 = 0) :
    ∀ p a : Fin 4, (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ Metric.ball x₁ δ₀, jacobianMat4 ψ w p a = jacobianMat4 ψ x₁ p a := by
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  let W : Set Vec4 := Metric.ball x₁ δ₀
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  -- Step 5: Koszul braid identity -> `jacobianMat4 ψ · p a` (`p, a ∈ {0, 3}`) is constant on `W`.
  have hJ_cd : ∀ α μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 ψ z α μ) U₁ :=
    fun α μ => contDiffOn_pderiv4_top μ hψ.isOpen_src ((contDiff_coord4 α).comp_contDiffOn hψ_top)
  have hJ_diffW : ∀ α μ : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => jacobianMat4 ψ z α μ) w :=
    fun α μ w hw => ((hJ_cd α μ).contDiffAt
      (hψ.isOpen_src.mem_nhds (hW_sub hw))).differentiableAt (by simp)
  have hψ_cd2 : ∀ α : Fin 4, ∀ w ∈ W, ContDiffAt ℝ 2 (fun z => ψ z α) w := fun α w hw =>
    (((contDiff_coord4 α).comp_contDiffOn hψ_top).contDiffAt
      (hψ.isOpen_src.mem_nhds (hW_sub hw))).of_le (by simp)
  have hG'_comp_kill_zero : ∀ p r a : Fin 4, (a = 0 ∨ a = 3) → ∀ w ∈ W,
      pderiv4 a (fun z => G' (ψ z) p r) w = 0 := by
    intro p r a ha w hw
    have hwU := hW_sub hw
    have hdG' := ((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hdG' (hψ_diff w hwU) a]
    rcases dek_entry_indep_v_phi a₀ N q' p r hdG' with ⟨hd0, hd3⟩
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hJa : jacobianMat4 ψ w 1 a = 0 ∧ jacobianMat4 ψ w 2 a = 0 := by
      rcases ha with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    simp [Fin.sum_univ_four, hd0, hd3, hJa.1, hJa.2]
  have hG'_comp_diffW : ∀ p r : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => G' (ψ z) p r) w := by
    intro p r w hw
    have hwU := hW_sub hw
    exact (((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)).comp
      w (hψ_diff w hwU)
  -- Helper cancelling `K'(ψ w)` and `A(w)` when `w 1 ≠ 0`
  have hcancel_KA : ∀ {u₀ u₃ : ℝ} {w : Vec4}, w ∈ W → w 1 ≠ 0 →
      (u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 0 +
        (u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 0 = 0 →
      (u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 3 +
        (u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 3 = 0 →
      u₀ = 0 ∧ u₃ = 0 := by
    intro u₀ u₃ w hw hw1 heq0 heq3
    have hwU := hW_sub hw
    have hdetA : jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 3 0 * jacobianMat4 ψ w 0 3 ≠ 0 := by
      have h := hdetA_ne w hw; intro h0; apply h; linarith
    have hv := solve_lin2_hom
      (a₁ := jacobianMat4 ψ w 0 0) (b₁ := jacobianMat4 ψ w 3 0)
      (a₂ := jacobianMat4 ψ w 0 3) (b₂ := jacobianMat4 ψ w 3 3)
      (u := u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0)
      (v := u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3)
      (by linear_combination heq0) (by linear_combination heq3) hdetA
    have hψw1 : (ψ w) 1 ≠ 0 := fun h0 => hw1 ((hhor_iff w hw).mp h0)
    have hkg₂ := dek_killing_gram_det a₀ N q' (ψ w) (ne_of_gt (hU₂ (hψ.mapsTo hwU)).2)
    dsimp only at hkg₂
    change G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2 = _ at hkg₂
    have h1my' : 1 - ((ψ w) 2) ^ 2 ≠ 0 :=
      ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hU₂ (hψ.mapsTo hwU)).1)
    have hdetK : G' (ψ w) 0 0 * G' (ψ w) 3 3 - G' (ψ w) 3 0 * G' (ψ w) 0 3 ≠ 0 := by
      rw [hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0, ← sq, hkg₂]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha_ne))
        (pow_ne_zero 2 hψw1)) h1my'
    exact solve_lin2_hom
      (a₁ := G' (ψ w) 0 0) (b₁ := G' (ψ w) 3 0)
      (a₂ := G' (ψ w) 0 3) (b₂ := G' (ψ w) 3 3)
      (u := u₀) (v := u₃)
      (by linear_combination hv.1) (by linear_combination hv.2) hdetK
  -- First: `∂_a J_{p b} = 0` for `a, p, b ∈ {0, 3}` on `W`
  have hdA_kill : ∀ a p b : Fin 4, (a = 0 ∨ a = 3) → (p = 0 ∨ p = 3) → (b = 0 ∨ b = 3) →
      ∀ w ∈ W, pderiv4 a (fun z => jacobianMat4 ψ z p b) w = 0 := by
    let H : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w a b c =>
      (pderiv4 a (fun z => jacobianMat4 ψ z 0 b) w * G' (ψ w) 0 0 +
       pderiv4 a (fun z => jacobianMat4 ψ z 3 b) w * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 c +
      (pderiv4 a (fun z => jacobianMat4 ψ z 0 b) w * G' (ψ w) 0 3 +
       pderiv4 a (fun z => jacobianMat4 ψ z 3 b) w * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 c
    have hH_symm : ∀ w ∈ W, ∀ a b c : Fin 4, H w a b c = H w b a c := by
      intro w hw a b c
      dsimp only [H, jacobianMat4]
      rw [pderiv4_comm a b (hψ_cd2 0 w hw), pderiv4_comm a b (hψ_cd2 3 w hw)]
    have hH_skew : ∀ w ∈ W, ∀ a b c : Fin 4,
        (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
        H w a b c + H w a c b = 0 := by
      intro w hw a b c ha hb hc
      have hwU := hW_sub hw
      have hev : (fun z => G z b c) =ᶠ[𝓝 w] fun z =>
          jacobianMat4 ψ z 0 b * G' (ψ z) 0 0 * jacobianMat4 ψ z 0 c +
          jacobianMat4 ψ z 0 b * G' (ψ z) 0 3 * jacobianMat4 ψ z 3 c +
          jacobianMat4 ψ z 3 b * G' (ψ z) 3 0 * jacobianMat4 ψ z 0 c +
          jacobianMat4 ψ z 3 b * G' (ψ z) 3 3 * jacobianMat4 ψ z 3 c := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        exact hkill_pb z hz b c hb hc
      have hdG_zero : pderiv4 a (fun z => G z b c) w = 0 := by
        have hdG := ((hvac₁.smooth b c).contDiffAt
          (hvac₁.isOpen_domain.mem_nhds (hU₁ hwU))).differentiableAt (by simp)
        rcases dek_entry_indep_v_phi a₀ N q b c hdG with ⟨h0, h3⟩
        rcases ha with rfl | rfl <;> assumption
      have hlhs := (pderiv4_eq_of_eventuallyEq hev a).symm.trans hdG_zero
      have hterm : ∀ p r : Fin 4,
          pderiv4 a (fun z => jacobianMat4 ψ z p b * G' (ψ z) p r * jacobianMat4 ψ z r c) w =
            pderiv4 a (fun z => jacobianMat4 ψ z p b) w * G' (ψ w) p r * jacobianMat4 ψ w r c +
            jacobianMat4 ψ w p b * G' (ψ w) p r * pderiv4 a (fun z => jacobianMat4 ψ z r c) w := by
        intro p r
        rw [pderiv4_mul ((hJ_diffW p b w hw).fun_mul (hG'_comp_diffW p r w hw)) (hJ_diffW r c w hw),
          pderiv4_mul (hJ_diffW p b w hw) (hG'_comp_diffW p r w hw),
          hG'_comp_kill_zero p r a ha w hw]
        ring
      have h00_d := hterm 0 0; have h03_d := hterm 0 3
      have h30_d := hterm 3 0; have h33_d := hterm 3 3
      have d1 := ((hJ_diffW 0 b w hw).fun_mul (hG'_comp_diffW 0 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
      have d2 := ((hJ_diffW 0 b w hw).fun_mul (hG'_comp_diffW 0 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
      have d3 := ((hJ_diffW 3 b w hw).fun_mul (hG'_comp_diffW 3 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
      have d4 := ((hJ_diffW 3 b w hw).fun_mul (hG'_comp_diffW 3 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
      rw [pderiv4_add ((d1.fun_add d2).fun_add d3) d4, pderiv4_add (d1.fun_add d2) d3,
        pderiv4_add d1 d2, h00_d, h03_d, h30_d, h33_d] at hlhs
      have hsym30 := hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0
      dsimp only [H]
      rw [hsym30] at hlhs ⊢
      linarith
    have hH_zero : ∀ w ∈ W, ∀ a b c : Fin 4,
        (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) → H w a b c = 0 := by
      intro w hw a b c ha hb hc
      have e1 := hH_skew w hw a b c ha hb hc
      have e2 := hH_skew w hw b a c hb ha hc
      have e3 := hH_skew w hw c a b hc ha hb
      have s1 := hH_symm w hw a b c
      have s2 := hH_symm w hw a c b
      have s3 := hH_symm w hw b c a
      linarith
    intro a p b ha hp hb
    have hcont : ContinuousOn (pderiv4 a (fun z => jacobianMat4 ψ z p b)) W :=
      ((contDiffOn_pderiv4_top a hψ.isOpen_src (hJ_cd p b)).mono hW_sub).continuousOn
    refine eq_zero_on_of_eq_zero_off_coord_zero4 1 Metric.isOpen_ball hcont ?_
    intro w hw hw1
    have hres := hcancel_KA hw hw1
      (hH_zero w hw a b 0 ha hb (Or.inl rfl))
      (hH_zero w hw a b 3 ha hb (Or.inr rfl))
    rcases hp with rfl | rfl
    · exact hres.1
    · exact hres.2
  -- Second: `∂_i J_{p a} = 0` for `i ∈ {1, 2}` and `p, a ∈ {0, 3}` on `W`
  have hdA_trans : ∀ i p a : Fin 4, (i = 1 ∨ i = 2) → (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ W, pderiv4 i (fun z => jacobianMat4 ψ z p a) w = 0 := by
    intro i p a hi hp ha
    have hcont : ContinuousOn (pderiv4 i (fun z => jacobianMat4 ψ z p a)) W :=
      ((contDiffOn_pderiv4_top i hψ.isOpen_src (hJ_cd p a)).mono hW_sub).continuousOn
    refine eq_zero_on_of_eq_zero_off_coord_zero4 1 Metric.isOpen_ball hcont ?_
    intro w hw hw1
    have hwU := hW_sub hw
    have hrel : ∀ c : Fin 4, (c = 0 ∨ c = 3) →
        (pderiv4 i (fun z => jacobianMat4 ψ z 0 a) w * G' (ψ w) 0 0 +
         pderiv4 i (fun z => jacobianMat4 ψ z 3 a) w * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 c +
        (pderiv4 i (fun z => jacobianMat4 ψ z 0 a) w * G' (ψ w) 0 3 +
         pderiv4 i (fun z => jacobianMat4 ψ z 3 a) w * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 c = 0 := by
      intro c hc
      have hev : (fun z => G z i c) =ᶠ[𝓝 w] fun z =>
          ∑ α : Fin 4, (jacobianMat4 ψ z α i * G' (ψ z) α 0 * jacobianMat4 ψ z 0 c +
                        jacobianMat4 ψ z α i * G' (ψ z) α 3 * jacobianMat4 ψ z 3 c) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        have hpb_ic : G z i c = pullbackSym2_4 ψ G' z i c :=
          congr_fun (congr_fun (hψ.pullback_metric z (hW_sub hz)).symm i) c
        rw [hpb_ic, pullbackSym2_4_apply]
        rcases hJ_kill_zero z hz with ⟨h10, h20, h13, h23⟩
        have hJc : jacobianMat4 ψ z 1 c = 0 ∧ jacobianMat4 ψ z 2 c = 0 := by
          rcases hc with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [Fin.sum_univ_four, hJc.1, hJc.2]
      have hdG_zero : pderiv4 a (fun z => G z i c) w = 0 := by
        have hdG := ((hvac₁.smooth i c).contDiffAt
          (hvac₁.isOpen_domain.mem_nhds (hU₁ hwU))).differentiableAt (by simp)
        rcases dek_entry_indep_v_phi a₀ N q i c hdG with ⟨h0, h3⟩
        rcases ha with rfl | rfl <;> assumption
      have hlhs := (pderiv4_eq_of_eventuallyEq hev a).symm.trans hdG_zero
      rw [pderiv4_sum Finset.univ (fun α _ =>
        (((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)).fun_mul (hJ_diffW 0 c w hw)).fun_add
        (((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)).fun_mul (hJ_diffW 3 c w hw)))]
        at hlhs
      have hterm : ∀ α : Fin 4,
          pderiv4 a (fun z => jacobianMat4 ψ z α i * G' (ψ z) α 0 * jacobianMat4 ψ z 0 c +
            jacobianMat4 ψ z α i * G' (ψ z) α 3 * jacobianMat4 ψ z 3 c) w =
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w * G' (ψ w) α 0 * jacobianMat4 ψ w 0 c +
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w * G' (ψ w) α 3 * jacobianMat4 ψ w 3 c := by
        intro α
        have d0 := ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
        have d3 := ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
        rw [pderiv4_add d0 d3,
          pderiv4_mul ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)) (hJ_diffW 0 c w hw),
          pderiv4_mul (hJ_diffW α i w hw) (hG'_comp_diffW α 0 w hw),
          pderiv4_mul ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)) (hJ_diffW 3 c w hw),
          pderiv4_mul (hJ_diffW α i w hw) (hG'_comp_diffW α 3 w hw),
          hG'_comp_kill_zero α 0 a ha w hw, hG'_comp_kill_zero α 3 a ha w hw,
          hdA_kill a 0 c ha (Or.inl rfl) hc w hw, hdA_kill a 3 c ha (Or.inr rfl) hc w hw]
        have hcomm : pderiv4 a (fun z => jacobianMat4 ψ z α i) w =
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w :=
          pderiv4_comm a i (hψ_cd2 α w hw)
        rw [hcomm]; ring
      simp_rw [hterm] at hlhs
      have hvan1 : pderiv4 i (fun z => jacobianMat4 ψ z 1 a) w = 0 := by
        refine pderiv4_eq_of_eventuallyEq (f₂ := fun _ => 0) ?_ i |>.trans (pderiv4_const i 0 w)
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        rcases hJ_kill_zero z hz with ⟨h10, _, h13, _⟩
        rcases ha with rfl | rfl <;> assumption
      have hvan2 : pderiv4 i (fun z => jacobianMat4 ψ z 2 a) w = 0 := by
        refine pderiv4_eq_of_eventuallyEq (f₂ := fun _ => 0) ?_ i |>.trans (pderiv4_const i 0 w)
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        rcases hJ_kill_zero z hz with ⟨_, h20, _, h23⟩
        rcases ha with rfl | rfl <;> assumption
      simp only [Fin.sum_univ_four, hvan1, hvan2, zero_mul, add_zero] at hlhs
      linarith
    have hres := hcancel_KA hw hw1 (hrel 0 (Or.inl rfl)) (hrel 3 (Or.inr rfl))
    rcases hp with rfl | rfl
    · exact hres.1
    · exact hres.2
  have hA_const : ∀ p a : Fin 4, (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ W, jacobianMat4 ψ w p a = jacobianMat4 ψ x₁ p a := by
    intro p a hp ha
    refine eq_const_on_ball_of_pderiv4_zero hδ₀_pos
      (((hJ_cd p a).mono hW_sub).differentiableOn (by simp)) ?_
    intro μ w hw
    fin_cases μ
    · exact hdA_kill 0 p a (Or.inl rfl) hp ha w hw
    · exact hdA_trans 1 p a (Or.inl rfl) hp ha w hw
    · exact hdA_trans 2 p a (Or.inr rfl) hp ha w hw
    · exact hdA_kill 3 p a (Or.inr rfl) hp ha w hw
  exact hA_const

/-- Unmarked local `C²` Killing-frame locking and orientation dichotomy around an off-equatorial
horizon point: every unmarked `C²` (`(2 : ℕ∞) ≤ k`) local isometry `ψ` between
`distortedExtremalKerrMetric4 a₀ N q` and `distortedExtremalKerrMetric4 a₀ N q'` near any horizon
point `x₀ ∈ nhekHorizon4` is automatically `C^∞` and, on an open ball `W' ⊆ U₁` around an
off-equatorial horizon point `x₁ ∈ U₁ ∩ nhekHorizon4`, pushes forward `∂_v ↦ ∂_v` and `∂_φ ↦ ∂_φ`
identically while satisfying either `det(Dψ) > 0` on `W'` or `det(Dψ) < 0` on `W'`. -/
private lemma dek_unmarked_isometry_frame_lock {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ ∧
    ∃ (x₁ : Vec4) (W' : Set Vec4),
      x₁ ∈ nhekHorizon4 ∧ x₁ ∈ W' ∧ IsOpen W' ∧ W' ⊆ U₁ ∧
      (∀ w ∈ W', fderiv ℝ ψ w (basisVec4 0) = basisVec4 0) ∧
      (∀ w ∈ W', fderiv ℝ ψ w (basisVec4 3) = basisVec4 3) ∧
      ((∀ w ∈ W', 0 < (jacobianMat4 ψ w).det) ∨
       (∀ w ∈ W', (jacobianMat4 ψ w).det < 0)) := by
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  obtain ⟨hψ_top, x₁, δ₀, hδ₀_pos, hx₁_hor, hx₁_mem, hy₁_ne, hW_sub,
    hdetI_x₁, hchain_I, hJ_kill_zero, hdetA_ne, hkill_pb, hhor_iff, hhor_ysq⟩ :=
    dek_unmarked_killing_block_zero hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  let W : Set Vec4 := Metric.ball x₁ δ₀
  set y₁ : ℝ := x₁ 2
  have hy₁_abs : |y₁| < 1 := hx₁_hor.2
  have hA_const := dek_unmarked_killing_block_const ha₀ hU₁ hU₂ hψ hψ_top hδ₀_pos hW_sub
    hJ_kill_zero hdetA_ne hkill_pb hhor_iff
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  have hJ_cd : ∀ α μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 ψ z α μ) U₁ :=
    fun α μ => contDiffOn_pderiv4_top μ hψ.isOpen_src ((contDiff_coord4 α).comp_contDiffOn hψ_top)
  have hG'_comp_diffW : ∀ p r : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => G' (ψ z) p r) w := by
    intro p r w hw
    have hwU := hW_sub hw
    exact (((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)).comp
      w (hψ_diff w hwU)
  refine ⟨hψ_top, ?_⟩
  -- Step 6: Evaluate `jacobianMat4 ψ x₁` (`A(x₁) = I₂`, `J_{(1,2),(1,2)}(x₁) = diag(1, ε)`).
  have hx₁_W : x₁ ∈ W := Metric.mem_ball_self hδ₀_pos
  have hψx₁_1 : (ψ x₁) 1 = 0 := (hhor_iff x₁ hx₁_W).mpr hx₁_hor.1
  have hψx₁_hor : ψ x₁ ∈ nhekHorizon4 := ⟨hψx₁_1, (hU₂ (hψ.mapsTo hx₁_mem)).1⟩
  have hψx₁_ysq : ((ψ x₁) 2) ^ 2 = y₁ ^ 2 := by
    have h := hhor_ysq x₁ hx₁_W hx₁_hor.1
    have hx12 : x₁ 2 = y₁ := rfl
    rwa [hx12] at h
  let ε : ℝ := (ψ x₁) 2 / y₁
  have hε_mul : ε * y₁ = (ψ x₁) 2 := div_mul_cancel₀ _ hy₁_ne
  have hε_sq : ε ^ 2 = 1 := by
    dsimp only [ε]; rw [div_pow, hψx₁_ysq, div_self (pow_ne_zero 2 hy₁_ne)]
  have hε_ne : ε ≠ 0 := fun h0 => by rw [h0] at hε_sq; norm_num at hε_sq
  have hJ12_x₁ : jacobianMat4 ψ x₁ 1 2 = 0 := by
    have hd1 : DifferentiableAt ℝ (fun z => (ψ z) 1) x₁ :=
      (coordCLM4 1).differentiableAt.comp x₁ (hψ_diff x₁ hx₁_mem)
    refine pderiv4_eq_of_hasDerivAt hd1 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hopen_t : IsOpen ((fun t : ℝ => x₁ + t • basisVec4 2) ⁻¹' W) :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => x₁ + t • basisVec4 2) ⁻¹' W := by
      show x₁ + (0 : ℝ) • basisVec4 2 ∈ W; simp [hx₁_W]
    filter_upwards [hopen_t.mem_nhds h0_mem] with t ht
    exact (hhor_iff _ ht).mpr (by simp [hx₁_hor.1, basisVec4_apply])
  have hJ22_x₁ : jacobianMat4 ψ x₁ 2 2 = ε := by
    have hd2 : DifferentiableAt ℝ (fun z => (ψ z) 2) x₁ :=
      (coordCLM4 2).differentiableAt.comp x₁ (hψ_diff x₁ hx₁_mem)
    refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hlin_hd : HasDerivAt (fun t : ℝ => ε * (y₁ + t)) ε 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add y₁).const_mul ε
    refine hlin_hd.congr_of_eventuallyEq ?_
    let γ₂ : ℝ → Vec4 := fun t => x₁ + t • basisVec4 2
    have hγ₂_0 : γ₂ 0 = x₁ := by simp [γ₂]
    have hγ₂_cont : Continuous γ₂ := continuous_const.add (continuous_id.smul continuous_const)
    have hopen_W : IsOpen (γ₂ ⁻¹' W) := Metric.isOpen_ball.preimage hγ₂_cont
    have hf_cont : ContinuousAt (fun t : ℝ => (ψ (γ₂ t)) 2) 0 := by
      have hcψ : ContinuousAt (fun z => (ψ z) 2) (γ₂ 0) := by
        rw [hγ₂_0]; exact hd2.continuousAt
      exact hcψ.comp hγ₂_cont.continuousAt
    have hpos_prod : 0 < ((ψ (γ₂ 0)) 2) * (ε * (y₁ + 0)) := by
      rw [hγ₂_0, add_zero, ← hε_mul]
      exact mul_self_pos.mpr (mul_ne_zero hε_ne hy₁_ne)
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        0 < ((ψ (γ₂ t)) 2) * (ε * (y₁ + t)) :=
      (hf_cont.mul ((continuous_const.add continuous_id).const_mul ε).continuousAt).eventually
        (isOpen_Ioi.mem_nhds hpos_prod)
    have h0_mem : (0 : ℝ) ∈ γ₂ ⁻¹' W := by show γ₂ 0 ∈ W; rw [hγ₂_0]; exact hx₁_W
    filter_upwards [hopen_W.mem_nhds h0_mem, hev_pos] with t htW hprod
    have hsq : ((ψ (γ₂ t)) 2) ^ 2 = (ε * (y₁ + t)) ^ 2 := by
      have h := hhor_ysq (γ₂ t) htW (by simp [γ₂, hx₁_hor.1, basisVec4_apply])
      have hy_t : (γ₂ t) 2 = y₁ + t := by simp [γ₂, basisVec4_apply, y₁]
      rw [h, hy_t, mul_pow, hε_sq, one_mul]
    have hsum_ne : (ψ (γ₂ t)) 2 + ε * (y₁ + t) ≠ 0 := by
      intro h0
      have hpos_sq : 0 < ((ψ (γ₂ t)) 2 + ε * (y₁ + t)) ^ 2 := by
        nlinarith [sq_nonneg ((ψ (γ₂ t)) 2 - ε * (y₁ + t)), hprod]
      rw [h0] at hpos_sq; norm_num at hpos_sq
    have hfac : ((ψ (γ₂ t)) 2 - ε * (y₁ + t)) * ((ψ (γ₂ t)) 2 + ε * (y₁ + t)) = 0 := by
      linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
  have hJ11_21_x₁ : jacobianMat4 ψ x₁ 1 1 = 1 ∧ jacobianMat4 ψ x₁ 2 1 = 0 := by
    obtain ⟨_, hdr2_1⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q hx₁_hor
    obtain ⟨_, hdr3_1⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q hx₁_hor
    obtain ⟨_, hdr2_2⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q' hψx₁_hor
    obtain ⟨_, hdr3_2⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q' hψx₁_hor
    obtain ⟨_, hk_r2, _, hk_r3, _⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hx₁_hor
    obtain ⟨_, hk'_r2, _, hk'_r3, _⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hψx₁_hor
    dsimp only at hk_r2 hk_r3 hk'_r2 hk'_r3
    have hx12 : x₁ 2 = y₁ := rfl
    have hy4 : ((ψ x₁) 2) ^ 4 = y₁ ^ 4 := by
      linear_combination (((ψ x₁) 2) ^ 2 + y₁ ^ 2) * hψx₁_ysq
    have hy6 : ((ψ x₁) 2) ^ 6 = y₁ ^ 6 := by
      linear_combination (((ψ x₁) 2) ^ 4 + ((ψ x₁) 2) ^ 2 * y₁ ^ 2 + y₁ ^ 4) * hψx₁_ysq
    have hy8 : ((ψ x₁) 2) ^ 8 = y₁ ^ 8 := by
      linear_combination (((ψ x₁) 2) ^ 4 + y₁ ^ 4) * hy4
    have hr2_eq : pderiv4 1 (curvatureTrace4 2 G') (ψ x₁) =
        pderiv4 1 (curvatureTrace4 2 G) x₁ := by
      dsimp only [G, G']
      rw [hdr2_2 1, hdr2_1 1, hk'_r2, hk_r2, hψx₁_ysq, hy4, hy6, hx12]
    have hr3_eq : pderiv4 1 (curvatureTrace4 3 G') (ψ x₁) =
        pderiv4 1 (curvatureTrace4 3 G) x₁ := by
      dsimp only [G, G']
      rw [hdr3_2 1, hdr3_1 1, hk'_r3, hk_r3, hψx₁_ysq, hy4, hy6, hy8, hx12]
    have hy2_eq : pderiv4 2 (curvatureTrace4 2 G') (ψ x₁) =
        ε * pderiv4 2 (curvatureTrace4 2 G) x₁ := by
      have hc := hchain_I 2 x₁ hx₁_W 2
      rw [hJ12_x₁, hJ22_x₁, mul_zero, zero_add] at hc
      rw [hc]; linear_combination -(pderiv4 2 (curvatureTrace4 2 G') (ψ x₁)) * hε_sq
    have hy3_eq : pderiv4 2 (curvatureTrace4 3 G') (ψ x₁) =
        ε * pderiv4 2 (curvatureTrace4 3 G) x₁ := by
      have hc := hchain_I 3 x₁ hx₁_W 2
      rw [hJ12_x₁, hJ22_x₁, mul_zero, zero_add] at hc
      rw [hc]; linear_combination -(pderiv4 2 (curvatureTrace4 3 G') (ψ x₁)) * hε_sq
    have hc1_2 := hchain_I 2 x₁ hx₁_W 1
    have hc1_3 := hchain_I 3 x₁ hx₁_W 1
    rw [hr2_eq, hy2_eq] at hc1_2
    rw [hr3_eq, hy3_eq] at hc1_3
    have hsol := solve_lin2_hom (u := jacobianMat4 ψ x₁ 1 1 - 1) (v := ε * jacobianMat4 ψ x₁ 2 1)
      (by linarith) (by linarith) hdetI_x₁
    exact ⟨by linarith [hsol.1], (mul_eq_zero.mp hsol.2).resolve_left hε_ne⟩
  obtain ⟨hG₁_00, hG₁_01, _, hG₁_03, hG₁_33, _, hdr₁_03, hdr₁_33⟩ :=
    dek_horizon_killing_rjet ha₀ N q hx₁_hor
  obtain ⟨hG₂_00, hG₂_01, hG₂_02, hG₂_03, hG₂_33, hdr₂_00, hdr₂_03, hdr₂_33⟩ :=
    dek_horizon_killing_rjet ha₀ N q' hψx₁_hor
  dsimp only at hG₁_00 hG₁_01 hG₁_03 hG₁_33 hdr₁_03 hdr₁_33
  dsimp only at hG₂_00 hG₂_01 hG₂_02 hG₂_03 hG₂_33 hdr₂_00 hdr₂_03 hdr₂_33
  have hx12 : x₁ 2 = y₁ := rfl
  have h1my₁_pos : 0 < 1 - y₁ ^ 2 := by
    have hlt := abs_lt.mp hy₁_abs; nlinarith [hlt.1, hlt.2]
  have hc03_pos : 0 < 4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha₀)) h1my₁_pos) (by positivity)
  have hJ30_x₁ : jacobianMat4 ψ x₁ 3 0 = 0 := by
    have h00 := hkill_pb x₁ hx₁_W 0 0 (Or.inl rfl) (Or.inl rfl)
    have h30_0 : distortedExtremalKerrMetric4 a₀ N q' (ψ x₁) 3 0 = 0 := by
      have hs := hG'_symm (ψ x₁) (hψ.mapsTo hx₁_mem) 3 0
      dsimp only [G'] at hs
      rw [hs]; exact hG₂_03
    rw [h30_0, hG₁_00, hG₂_00, hG₂_03, hG₂_33, hψx₁_ysq] at h00
    have hmul0 : (jacobianMat4 ψ x₁ 3 0) ^ 2 *
        (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2)) = 0 := by
      linarith only [h00]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hc03_pos))
  have hJ00_x₁ : jacobianMat4 ψ x₁ 0 0 = 1 := by
    have h01 := (hψ.pullback_metric x₁ hx₁_mem)
    have h01_entry := congr_fun (congr_fun h01 0) 1
    rw [pullbackSym2_4_apply] at h01_entry
    rcases hJ_kill_zero x₁ hx₁_W with ⟨h10, h20, _, _⟩
    simp only [Fin.sum_univ_four, h10, h20, hJ30_x₁, zero_mul, add_zero] at h01_entry
    rw [hG₂_00, hG₂_01, hG₂_02, hG₂_03, hG₁_01, hψx₁_ysq, hx12, hJ11_21_x₁.1] at h01_entry
    have hpos : a₀ ^ 2 * (1 + y₁ ^ 2) ≠ 0 :=
      ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by positivity))
    exact mul_right_cancel₀ hpos (by linarith only [h01_entry])
  -- Differentiate constant-`A` Killing congruence at `x₁` along `e₁` to fix `J 3 3 = 1, J 0 3 = 0`:
  have hG'_r_at_x₁ : ∀ p r : Fin 4,
      pderiv4 1 (fun z => G' (ψ z) p r) x₁ = pderiv4 1 (fun w => G' w p r) (ψ x₁) := by
    intro p r
    have hdG' := ((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hx₁_mem)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hdG' (hψ_diff x₁ hx₁_mem) 1]
    rcases dek_entry_indep_v_phi a₀ N q' p r hdG' with ⟨hd0, hd3⟩
    simp [Fin.sum_univ_four, hd0, hd3, hJ11_21_x₁.1, hJ11_21_x₁.2]; rfl
  have hJ33_03_x₁ : jacobianMat4 ψ x₁ 3 3 = 1 ∧ jacobianMat4 ψ x₁ 0 3 = 0 := by
    set a₀₃ := jacobianMat4 ψ x₁ 0 3
    set a₃₃ := jacobianMat4 ψ x₁ 3 3
    have hev03 : (fun z => G z 0 3) =ᶠ[𝓝 x₁]
        fun z => G' (ψ z) 0 0 * a₀₃ + G' (ψ z) 0 3 * a₃₃ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_W] with z hz
      dsimp only [G, G']
      rw [hkill_pb z hz 0 3 (Or.inl rfl) (Or.inr rfl),
        hA_const 0 0 (Or.inl rfl) (Or.inl rfl) z hz,
        hA_const 3 0 (Or.inr rfl) (Or.inl rfl) z hz,
        hA_const 0 3 (Or.inl rfl) (Or.inr rfl) z hz,
        hA_const 3 3 (Or.inr rfl) (Or.inr rfl) z hz,
        hJ00_x₁, hJ30_x₁]
      ring
    have hev33 : (fun z => G z 3 3) =ᶠ[𝓝 x₁]
        fun z => a₀₃ ^ 2 * G' (ψ z) 0 0 + 2 * a₀₃ * a₃₃ * G' (ψ z) 0 3 +
          a₃₃ ^ 2 * G' (ψ z) 3 3 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_W] with z hz
      have hs := hG'_symm (ψ z) (hψ.mapsTo (hW_sub hz)) 3 0
      dsimp only [G'] at hs
      dsimp only [G, G']
      rw [hkill_pb z hz 3 3 (Or.inr rfl) (Or.inr rfl),
        hA_const 0 3 (Or.inl rfl) (Or.inr rfl) z hz,
        hA_const 3 3 (Or.inr rfl) (Or.inr rfl) z hz, hs]
      ring
    have hd03_eq := pderiv4_eq_of_eventuallyEq hev03 1
    rw [pderiv4_add ((hG'_comp_diffW 0 0 x₁ hx₁_W).mul_const a₀₃)
        ((hG'_comp_diffW 0 3 x₁ hx₁_W).mul_const a₃₃)] at hd03_eq
    have hmul_c : ∀ {f : Vec4 → ℝ} (c : ℝ), DifferentiableAt ℝ f x₁ →
        pderiv4 1 (fun z => f z * c) x₁ = pderiv4 1 f x₁ * c := by
      intro f c hf
      have heq : (fun z => f z * c) = fun z => c * f z := by ext z; ring
      rw [heq, pderiv4_const_mul hf c 1]; ring
    rw [hmul_c a₀₃ (hG'_comp_diffW 0 0 x₁ hx₁_W),
      hmul_c a₃₃ (hG'_comp_diffW 0 3 x₁ hx₁_W),
      hG'_r_at_x₁ 0 0, hG'_r_at_x₁ 0 3] at hd03_eq
    dsimp only [G, G'] at hd03_eq
    rw [hdr₁_03, hdr₂_00, hdr₂_03, hψx₁_ysq, hx12] at hd03_eq
    have ha33_eq : a₃₃ = 1 :=
      mul_left_cancel₀ (ne_of_gt hc03_pos) (by linarith only [hd03_eq])
    have hd33_eq := pderiv4_eq_of_eventuallyEq hev33 1
    rw [pderiv4_add
        (((hG'_comp_diffW 0 0 x₁ hx₁_W).const_mul (a₀₃ ^ 2)).fun_add
         ((hG'_comp_diffW 0 3 x₁ hx₁_W).const_mul (2 * a₀₃ * a₃₃)))
        ((hG'_comp_diffW 3 3 x₁ hx₁_W).const_mul (a₃₃ ^ 2)),
      pderiv4_add
        ((hG'_comp_diffW 0 0 x₁ hx₁_W).const_mul (a₀₃ ^ 2))
        ((hG'_comp_diffW 0 3 x₁ hx₁_W).const_mul (2 * a₀₃ * a₃₃)),
      pderiv4_const_mul (hG'_comp_diffW 0 0 x₁ hx₁_W) (a₀₃ ^ 2) 1,
      pderiv4_const_mul (hG'_comp_diffW 0 3 x₁ hx₁_W) (2 * a₀₃ * a₃₃) 1,
      pderiv4_const_mul (hG'_comp_diffW 3 3 x₁ hx₁_W) (a₃₃ ^ 2) 1,
      hG'_r_at_x₁ 0 0, hG'_r_at_x₁ 0 3, hG'_r_at_x₁ 3 3] at hd33_eq
    dsimp only [G, G'] at hd33_eq
    rw [hdr₁_33, hdr₂_00, hdr₂_03, hdr₂_33, hψx₁_ysq, hx12, ha33_eq] at hd33_eq
    have ha03_mul : a₀₃ * (2 * (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2))) = 0 := by
      linarith only [hd33_eq]
    have ha03_eq : a₀₃ = 0 :=
      (mul_eq_zero.mp ha03_mul).resolve_right (ne_of_gt (by positivity))
    exact ⟨ha33_eq, ha03_eq⟩
  -- Step 7: Shrink `W` to `W'` where `(jacobianMat4 ψ w).det` has the constant sign of `ε = ±1`.
  have hdet_x₁ : (jacobianMat4 ψ x₁).det = ε := by
    rcases hJ_kill_zero x₁ hx₁_W with ⟨h10, h20, h13, h23⟩
    rw [det_mat4_of_killing_block _ h10 h20 h13 h23, hJ00_x₁, hJ33_03_x₁.1, hJ33_03_x₁.2,
      hJ30_x₁, hJ11_21_x₁.1, hJ22_x₁, hJ12_x₁, hJ11_21_x₁.2]
    ring
  have hdet_cont : ContinuousAt (fun w => (jacobianMat4 ψ w).det) x₁ := by
    have hJ_at : ∀ a b : Fin 4, ContDiffAt ℝ (1 : ℕ∞ω) (fun w => jacobianMat4 ψ w a b) x₁ :=
      fun a b => ((hJ_cd a b).of_le (by simp)).contDiffAt (hψ.isOpen_src.mem_nhds hx₁_mem)
    exact (contDiffAt_matrix_det4 hJ_at).continuousAt
  have hpush0 : ∀ w ∈ W, fderiv ℝ ψ w (basisVec4 0) = basisVec4 0 := by
    intro w hw; ext α
    rw [← jacobianMat4_eq_fderiv_apply (hψ_diff w (hW_sub hw)) α 0]
    rcases hJ_kill_zero w hw with ⟨h10, h20, _, _⟩
    fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hA_const 0 0 (Or.inl rfl) (Or.inl rfl) w hw, hJ00_x₁]; simp [basisVec4_apply]
    · rw [h10]; simp [basisVec4_apply]
    · rw [h20]; simp [basisVec4_apply]
    · rw [hA_const 3 0 (Or.inr rfl) (Or.inl rfl) w hw, hJ30_x₁]; simp [basisVec4_apply]
  have hpush3 : ∀ w ∈ W, fderiv ℝ ψ w (basisVec4 3) = basisVec4 3 := by
    intro w hw; ext α
    rw [← jacobianMat4_eq_fderiv_apply (hψ_diff w (hW_sub hw)) α 3]
    rcases hJ_kill_zero w hw with ⟨_, _, h13, h23⟩
    fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hA_const 0 3 (Or.inl rfl) (Or.inr rfl) w hw, hJ33_03_x₁.2]; simp [basisVec4_apply]
    · rw [h13]; simp [basisVec4_apply]
    · rw [h23]; simp [basisVec4_apply]
    · rw [hA_const 3 3 (Or.inr rfl) (Or.inr rfl) w hw, hJ33_03_x₁.1]; simp [basisVec4_apply]
  have hε_cases : ε = 1 ∨ ε = -1 := by
    have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hε_cases with hε1 | hεm1
  · have hpos_x₁ : 0 < (jacobianMat4 ψ x₁).det := by rw [hdet_x₁, hε1]; norm_num
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx₁_W)
        (hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos_x₁)))
    refine ⟨x₁, Metric.ball x₁ δ₁, hx₁_hor, Metric.mem_ball_self hδ₁_pos, Metric.isOpen_ball,
      fun w hw => hW_sub (hball₁ hw).1,
      fun w hw => hpush0 w (hball₁ hw).1,
      fun w hw => hpush3 w (hball₁ hw).1,
      Or.inl fun w hw => (hball₁ hw).2⟩
  · have hneg_x₁ : (jacobianMat4 ψ x₁).det < 0 := by rw [hdet_x₁, hεm1]; norm_num
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx₁_W)
        (hdet_cont.eventually (isOpen_Iio.mem_nhds hneg_x₁)))
    refine ⟨x₁, Metric.ball x₁ δ₁, hx₁_hor, Metric.mem_ball_self hδ₁_pos, Metric.isOpen_ball,
      fun w hw => hW_sub (hball₁ hw).1,
      fun w hw => hpush0 w (hball₁ hw).1,
      fun w hw => hpush3 w (hball₁ hw).1,
      Or.inr fun w hw => (hball₁ hw).2⟩

private lemma pullbackSym2_4_to_bilinForm4 {Φ : Vec4 → Vec4} {g₁ g₂ : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (hpb : pullbackSym2_4 Φ g₂ x = g₁ x) (u v : Vec4) :
    bilinForm4 (g₂ (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = bilinForm4 (g₁ x) u v := by
  have hvec : ∀ w : Vec4, ∀ α : Fin 4,
      (fderiv ℝ Φ x w) α = ∑ μ : Fin 4, w μ * jacobianMat4 Φ x α μ := by
    intro w α
    have hcoord : HasFDerivAt (fun z => (Φ z) α) ((coordCLM4 α).comp (fderiv ℝ Φ x)) x :=
      (coordCLM4 α).hasFDerivAt.comp x hΦ.hasFDerivAt
    change ((coordCLM4 α).comp (fderiv ℝ Φ x)) w = _
    rw [← hcoord.fderiv, fderiv_apply_eq_sum_pderiv4]
    rfl
  rw [← hpb]
  unfold bilinForm4
  simp only [hvec u, hvec v, pullbackSym2_4_apply, Fin.sum_univ_four]
  ring

private lemma jacobianMat4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    jacobianMat4 (Φ₂ ∘ Φ₁) x = jacobianMat4 Φ₂ (Φ₁ x) * jacobianMat4 Φ₁ x := by
  ext m a
  have h2m : DifferentiableAt ℝ (fun w => Φ₂ w m) (Φ₁ x) :=
    (coordCLM4 m).differentiableAt.comp (Φ₁ x) h₂
  simp only [jacobianMat4, Matrix.mul_apply]
  exact pderiv4_comp_vec4 h2m h₁ a

private lemma pullbackSym2_4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {T : Sym2Field4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    pullbackSym2_4 (Φ₂ ∘ Φ₁) T x = pullbackSym2_4 Φ₁ (pullbackSym2_4 Φ₂ T) x := by
  unfold pullbackSym2_4
  simp only [Function.comp_apply, jacobianMat4_comp h₂ h₁, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Unmarked orientation-preserving local `C²` non-isometry**:
No unmarked orientation-preserving local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and `C^∞`)
diffeomorphism-isometry exists around any horizon point `x₀ ∈ nhekHorizon4` between distinct
multipole sequences `q ≠ q'` on `Icc 2 N` (separating even odd-multipole reflection twins). -/
theorem distortedExtremalKerr_not_oriented_unmarked_isometric {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedIsometry4 k
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ := by
  intro hψ_or
  have hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ :=
    { isOpen_src := hψ_or.isOpen_src
      isOpen_dst := hψ_or.isOpen_dst
      contDiff := hψ_or.contDiff
      mapsTo := hψ_or.mapsTo
      jacobian_det_ne_zero := fun x hx => ne_of_gt (hψ_or.jacobian_det_pos x hx)
      pullback_metric := hψ_or.pullback_metric }
  obtain ⟨hψ_top, x₁, W', hx₁_hor, hx₁_W', hW'_open, hW'_sub, hpush0, hpush3, _⟩ :=
    dek_unmarked_isometry_frame_lock hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne hx₁_hor hx₁_W'
    (hW'_sub.trans hU₁) hU₂ ψ ?_
  exact
    { isOpen_src := hW'_open
      isOpen_dst := hψ_or.isOpen_dst
      contDiff := (hψ_top.mono hW'_sub).of_le (by simp)
      mapsTo := fun w hw => hψ_or.mapsTo (hW'_sub hw)
      jacobian_det_pos := fun w hw => hψ_or.jacobian_det_pos w (hW'_sub hw)
      pullback_metric := fun w hw u v =>
        pullbackSym2_4_to_bilinForm4
          ((hψ_top.contDiffAt (hψ_or.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp))
          (hψ_or.pullback_metric w (hW'_sub hw)) u v
      pushforward_killing := fun w hw => hpush0 w hw
      pushforward_axial := fun w hw => hpush3 w hw }

/-- **Unmarked general (unoriented) local `C²` non-isometry**:
Without any Killing-field preservation, horizon preservation, coordinate fixing, orientation, or
analyticity assumption, no unmarked local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and `C^∞`)
diffeomorphism-isometry exists around any horizon point `x₀ ∈ nhekHorizon4` between
`distortedExtremalKerrMetric4 a₀ N q` and `distortedExtremalKerrMetric4 a₀ N q'` whenever
`(∃ n ∈ Icc 2 N, q n ≠ q' n)` and `(∃ n ∈ Icc 2 N, q n ≠ (-1)^n * q' n)`. -/
theorem distortedExtremalKerr_not_unmarked_isometric {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    (hne_flip : ∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalIsometry4 k
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ := by
  intro hψ
  obtain ⟨hψ_top, x₁, W', hx₁_hor, hx₁_W', hW'_open, hW'_sub, hpush0, hpush3, hdet_sign⟩ :=
    dek_unmarked_isometry_frame_lock hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  rcases hdet_sign with hpos | hneg
  · refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne hx₁_hor hx₁_W'
      (hW'_sub.trans hU₁) hU₂ ψ ?_
    exact
      { isOpen_src := hW'_open
        isOpen_dst := hψ.isOpen_dst
        contDiff := (hψ_top.mono hW'_sub).of_le (by simp)
        mapsTo := fun w hw => hψ.mapsTo (hW'_sub hw)
        jacobian_det_pos := hpos
        pullback_metric := fun w hw u v =>
          pullbackSym2_4_to_bilinForm4
            ((hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp))
            (hψ.pullback_metric w (hW'_sub hw)) u v
        pushforward_killing := hpush0
        pushforward_axial := hpush3 }
  · -- Orientation-reversing branch (`det(Dψ) < 0`): compose with `equatorialReflect4`!
    let U₂_flip : Set Vec4 := equatorialReflect4 ⁻¹' U₂
    have hU₂_flip_open : IsOpen U₂_flip :=
      hψ.isOpen_dst.preimage contDiff_equatorialReflect4.continuous
    have hU₂_flip_sub :
        U₂_flip ⊆ distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q') := by
      intro z hz
      have h := mapsTo_equatorialReflect4_dekDomain a₀ N q' (hU₂ hz)
      simpa [equatorialReflect4_involutive] using h
    let ψ_flip : Vec4 → Vec4 := equatorialReflect4 ∘ ψ
    have hψ_flip_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ_flip W' :=
      contDiff_equatorialReflect4.comp_contDiffOn (hψ_top.mono hW'_sub)
    have hdiff_ψ : ∀ w ∈ W', DifferentiableAt ℝ ψ w := fun w hw =>
      (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp)
    have hdiff_eq : ∀ y : Vec4, DifferentiableAt ℝ equatorialReflect4 y := fun y =>
      (contDiff_equatorialReflect4.differentiable (by simp)).differentiableAt
    have hpb_flip : ∀ w ∈ W',
        pullbackSym2_4 ψ_flip
          (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q')) w =
          distortedExtremalKerrMetric4 a₀ N q w := by
      intro w hw
      rw [pullbackSym2_4_comp (hdiff_eq (ψ w)) (hdiff_ψ w hw)]
      have heq_fn : pullbackSym2_4 equatorialReflect4
          (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q')) =
          distortedExtremalKerrMetric4 a₀ N q' := by
        ext z i j; exact congr_fun (congr_fun (equatorialReflect4_pullback_dek a₀ N q' z) i) j
      rw [heq_fn, hψ.pullback_metric w (hW'_sub hw)]
    refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne_flip hx₁_hor hx₁_W'
      (hW'_sub.trans hU₁) hU₂_flip_sub ψ_flip ?_
    refine
      { isOpen_src := hW'_open
        isOpen_dst := hU₂_flip_open
        contDiff := hψ_flip_cd.of_le (by simp)
        mapsTo := fun w hw => by
          change equatorialReflect4 (equatorialReflect4 (ψ w)) ∈ U₂
          rw [equatorialReflect4_involutive]
          exact hψ.mapsTo (hW'_sub hw)
        jacobian_det_pos := fun w hw => by
          change 0 < (jacobianMat4 ψ_flip w).det
          rw [jacobianMat4_comp (hdiff_eq (ψ w)) (hdiff_ψ w hw), Matrix.det_mul,
            det_jacobianMat4_equatorialReflect4]
          linarith [hneg w hw]
        pullback_metric := fun w hw u v =>
          pullbackSym2_4_to_bilinForm4 ((hdiff_eq (ψ w)).comp w (hdiff_ψ w hw))
            (hpb_flip w hw) u v
        pushforward_killing := fun w hw => by
          dsimp [horizonGeneratorVec4, ψ_flip]
          rw [fderiv_comp w (hdiff_eq (ψ w)) (hdiff_ψ w hw),
            ContinuousLinearMap.comp_apply, hpush0 w hw]
          ext α
          rw [← jacobianMat4_eq_fderiv_apply (hdiff_eq (ψ w)) α 0,
            jacobianMat4_equatorialReflect4]
          fin_cases α <;> simp [basisVec4_apply]
        pushforward_axial := fun w hw => by
          dsimp [axialVec4, ψ_flip]
          rw [fderiv_comp w (hdiff_eq (ψ w)) (hdiff_ψ w hw),
            ContinuousLinearMap.comp_apply, hpush3 w hw]
          ext α
          rw [← jacobianMat4_eq_fderiv_apply (hdiff_eq (ψ w)) α 3,
            jacobianMat4_equatorialReflect4]
          fin_cases α <;> simp [basisVec4_apply] }

/-! #### 2.4 Two-chart `S²` polar-chart unmarked `C²` non-isometry (including North and South poles) -/

/-- Maximal open two-sided stereographic polar domain
`Ω_polar(b) = {z = (v, r, X, Y) ∈ ℝ⁴ | dekBs a₀ N q r (y_b(X, Y)) > 0}` on which
`distortedExtremalKerrPolarMetric4 b a₀ N q` is smooth and contains the entire polar horizon
`{z ∈ ℝ⁴ | z 1 = 0}` (including the pole `(v, 0, 0, 0)`). -/
def distortedExtremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Set Vec4 :=
  {z : Vec4 | 0 < dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))}

lemma isOpen_distortedExtremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsOpen (distortedExtremalKerrPolarDomain4 isNorth a₀ N q) := by
  have hcd_sy : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoY isNorth (z 2) (z 3)) :=
    (contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))
  have hcd_B : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))) :=
    (contDiff_dekBs a₀ N q).comp ((contDiff_coord4 1).prodMk hcd_sy)
  exact isOpen_lt continuous_const hcd_B.continuous

lemma polarHorizon_subset_distortedExtremalKerrPolarDomain4 (isNorth : Bool)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) {z : Vec4} (hz : z 1 = 0) :
    z ∈ distortedExtremalKerrPolarDomain4 isNorth a₀ N q := by
  show 0 < dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))
  rw [hz]; unfold dekBs
  have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
  nlinarith [sq_nonneg (stereoY isNorth (z 2) (z 3))]

private lemma det_jacobianMat4_cylToStereo4 (isNorth : Bool) {x : Vec4} (hx : |x 2| < 1) :
    (jacobianMat4 (cylToStereo4 isNorth) x).det =
      -poleSign isNorth / (1 + poleSign isNorth * x 2) ^ 2 := by
  set ε := poleSign isNorth
  have hlt := abs_lt.mp hx
  have h1my_pos : 0 < 1 - ε * x 2 := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py_pos : 0 < 1 + ε * x 2 := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_pos : 0 < (1 - ε * x 2) / (1 + ε * x 2) := div_pos h1my_pos h1py_pos
  have hρ_ne : Real.sqrt ((1 - ε * x 2) / (1 + ε * x 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have h1py_ne : 1 + ε * x 2 ≠ 0 := ne_of_gt h1py_pos
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  rw [jacobianMat4_cylToStereo4 isNorth hx, det_block2_2_mat4]
  dsimp only [ε] at h1py_ne hρ_ne ⊢
  apply sub_eq_zero.mp
  field_simp [h1py_ne, hρ_ne]
  linear_combination -poleSign isNorth * hcs

private lemma cylToStereo4_right_inv_of_ne_zeroX (isNorth : Bool) {z : Vec4} (hz2 : z 2 ≠ 0) :
    let x := stereoToCylX4 isNorth z + (if 0 < z 2 then (0 : ℝ) else Real.pi) • basisVec4 3
    |x 2| < 1 ∧ cylToStereo4 isNorth x = z := by
  dsimp only
  set X := z 2
  set Y := z 3
  set ε := poleSign isNorth
  let x := stereoToCylX4 isNorth z + (if 0 < X then (0 : ℝ) else Real.pi) • basisVec4 3
  have hXY_pos : 0 < X ^ 2 + Y ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg Y])
  have hx0 : x 0 = z 0 := by dsimp [x]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx1 : x 1 = z 1 := by dsimp [x]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx2 : x 2 = stereoY isNorth X Y := by
    dsimp [x, X, Y]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx2_abs : |x 2| < 1 := by
    rw [hx2]; exact abs_stereoY_lt_one_of_ne (ne_of_gt hXY_pos) isNorth
  refine ⟨hx2_abs, ?_⟩
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hε2 : ε ^ 2 = 1 := poleSign_sq isNorth
  have h1py : 1 + ε * stereoY isNorth X Y = 2 / (1 + (X ^ 2 + Y ^ 2)) := by
    unfold stereoY; change 1 + ε * (ε * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))) = _
    apply sub_eq_zero.mp; field_simp [hp_ne]
    linear_combination (1 - (X ^ 2 + Y ^ 2)) * hε2
  have h1my : 1 - ε * stereoY isNorth X Y = 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) := by
    unfold stereoY; change 1 - ε * (ε * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))) = _
    apply sub_eq_zero.mp; field_simp [hp_ne]
    linear_combination -(1 - (X ^ 2 + Y ^ 2)) * hε2
  have hquot : (1 - poleSign isNorth * x 2) / (1 + poleSign isNorth * x 2) = X ^ 2 + Y ^ 2 := by
    change (1 - ε * x 2) / (1 + ε * x 2) = X ^ 2 + Y ^ 2
    rw [hx2, h1my, h1py]; field_simp [hp_ne]
  set ρ := Real.sqrt (X ^ 2 + Y ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hXY_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h1div_sq : 1 + (Y / X) ^ 2 = (X ^ 2 + Y ^ 2) / X ^ 2 := by
    field_simp [hz2]
  have hsqrt_div : Real.sqrt (1 + (Y / X) ^ 2) = ρ / |X| := by
    rw [h1div_sq, Real.sqrt_div (le_of_lt hXY_pos), Real.sqrt_sq_eq_abs]
  have hx3 : x 3 = Real.arctan (Y / X) + (if 0 < X then (0 : ℝ) else Real.pi) := by
    dsimp [x, X, Y]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hX_abs_ne : |X| ≠ 0 := abs_ne_zero.mpr hz2
  have hcos_atan : Real.cos (Real.arctan (Y / X)) = |X| / ρ := by
    rw [Real.cos_arctan, hsqrt_div]; field_simp [hρ_ne, hX_abs_ne]
  have hsin_atan : Real.sin (Real.arctan (Y / X)) = Y * |X| / (X * ρ) := by
    rw [Real.sin_arctan, hsqrt_div]; field_simp [hz2, hρ_ne, hX_abs_ne]
  have hrcos : ρ * Real.cos (x 3) = X ∧ ρ * Real.sin (x 3) = Y := by
    rw [hx3]
    split_ifs with hpos
    · rw [add_zero, hcos_atan, hsin_atan, abs_of_pos hpos]
      exact ⟨by field_simp [hρ_ne], by field_simp [hz2, hρ_ne]⟩
    · have hneg : X < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz2
      rw [Real.cos_add_pi, Real.sin_add_pi, hcos_atan, hsin_atan, abs_of_neg hneg]
      exact ⟨by field_simp [hρ_ne], by field_simp [hz2, hρ_ne]⟩
  change cylToStereo4 isNorth x = z
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cylToStereo4, hquot, hx0, hx1, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact hrcos.1
  · exact hrcos.2

private lemma exists_off_pole_horizon_image {U₁ : Set Vec4} (hU₁_open : IsOpen U₁)
    {z₀ : Vec4} (hz₀_mem : z₀ ∈ U₁) (hz₀_hor : z₀ 1 = 0)
    {ψ : Vec4 → Vec4} (hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z)
    (hψ_det : ∀ z ∈ U₁, (jacobianMat4 ψ z).det ≠ 0) :
    ∃ z₁ ∈ U₁, z₁ 1 = 0 ∧ z₁ 2 ≠ 0 ∧ (((ψ z₁) 2) ^ 2 + ((ψ z₁) 3) ^ 2 ≠ 0) := by
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU₁_open z₀ hz₀_mem
  let zs : Vec4 := if z₀ 2 = 0 then z₀ + (ε₀ / 2) • basisVec4 2 else z₀
  have hzs_hor : zs 1 = 0 := by
    dsimp only [zs]; split_ifs <;> simp [hz₀_hor, basisVec4_apply]
  have hzs_2_ne : zs 2 ≠ 0 := by
    dsimp only [zs]; split_ifs with h0
    · simp [h0, basisVec4_apply]; linarith
    · exact h0
  have hzs_mem : zs ∈ U₁ := by
    dsimp only [zs]; split_ifs with h0
    · apply hball₀
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hnb : ‖basisVec4 2‖ = 1 := by simp [basisVec4, PiLp.norm_single]
      rw [hnb, mul_one, abs_of_pos (half_pos hε₀_pos)]
      exact half_lt_self hε₀_pos
    · exact hz₀_mem
  obtain ⟨δ_raw, hδ_raw_pos, hball_s⟩ := Metric.isOpen_iff.mp hU₁_open zs hzs_mem
  let δs : ℝ := min δ_raw (|zs 2| / 2)
  have hδs_pos : 0 < δs := lt_min hδ_raw_pos (half_pos (abs_pos.mpr hzs_2_ne))
  have hBs_sub : Metric.ball zs δs ⊆ U₁ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_s
  have hBs_z2 : ∀ z ∈ Metric.ball zs δs, z 2 ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hle : |(z - zs) 2| ≤ ‖z - zs‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - zs) 2
    have hlt : |z 2 - zs 2| < |zs 2| / 2 :=
      lt_of_le_of_lt hle (lt_of_lt_of_le hz (min_le_right _ _))
    intro hz2; rw [hz2, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hzs_2_ne]
  by_contra hnone
  push Not at hnone
  have hzero_on : ∀ a : Fin 4, (a = 0 ∨ a = 2 ∨ a = 3) →
      jacobianMat4 ψ zs 2 a = 0 ∧ jacobianMat4 ψ zs 3 a = 0 := by
    intro a ha
    have hmem_t : ∀ t : ℝ, |t| < δs → zs + t • basisVec4 a ∈ Metric.ball zs δs := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hnb : ‖basisVec4 a‖ = 1 := by simp [basisVec4, PiLp.norm_single]
      rwa [hnb, mul_one]
    have hhor_t : ∀ t : ℝ, (zs + t • basisVec4 a) 1 = 0 := by
      intro t
      rcases ha with rfl | rfl | rfl <;> simp [hzs_hor, basisVec4_apply]
    have hval_t : ∀ i : Fin 4, (i = 2 ∨ i = 3) →
        ∀ t : ℝ, |t| < δs → (ψ (zs + t • basisVec4 a)) i = 0 := by
      intro i hi t ht
      have hball_t := hmem_t t ht
      have hsq0 := hnone (zs + t • basisVec4 a) (hBs_sub hball_t) (hhor_t t)
        (hBs_z2 _ hball_t)
      rcases hi with rfl | rfl
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((ψ (zs + t • basisVec4 a)) 3)])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((ψ (zs + t • basisVec4 a)) 2)])
    refine ⟨?_, ?_⟩
    · refine pderiv4_eq_of_hasDerivAt ((coordCLM4 2).differentiableAt.comp zs (hψ_diff zs hzs_mem))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδs_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hval_t 2 (Or.inl rfl) t ht
    · refine pderiv4_eq_of_hasDerivAt ((coordCLM4 3).differentiableAt.comp zs (hψ_diff zs hzs_mem))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδs_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hval_t 3 (Or.inr rfl) t ht
  have h0 := hzero_on 0 (Or.inl rfl)
  have h2 := hzero_on 2 (Or.inr (Or.inl rfl))
  have h3 := hzero_on 3 (Or.inr (Or.inr rfl))
  have hdet0 : (jacobianMat4 ψ zs).det = 0 := by
    rw [Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove,
      h0.1, h0.2, h2.1, h2.2, h3.1, h3.2]
  exact hψ_det zs hzs_mem hdet0

/-- **Two-chart `S²` polar-chart unmarked general (unoriented) local `C²` non-isometry**:
Across both North (`true`) and South (`false`) stereographic polar charts `b₁, b₂ : Bool` and around
**every** horizon point `z₀ ∈ U₁` with `z₀ 1 = 0` (including the North pole `(v₀, 0, 0, 0)` and
South pole `(v₀, 0, 0, 0)`), no unmarked local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and
`C^∞`) diffeomorphism-isometry exists between `distortedExtremalKerrPolarMetric4 b₁ a₀ N q` and
`distortedExtremalKerrPolarMetric4 b₂ a₀ N q'` whenever `(∃ n ∈ Icc 2 N, q n ≠ q' n)` and
`(∃ n ∈ Icc 2 N, q n ≠ (-1)^n * q' n)`. -/
theorem distortedExtremalKerrPolarMetric4_not_unmarked_isometric
    (b₁ b₂ : Bool) {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    (hne_flip : ∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n)
    {z₀ : Vec4} (hz₀_hor : z₀ 1 = 0)
    {U₁ U₂ : Set Vec4} (hz₀_mem : z₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrPolarDomain4 b₂ a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalIsometry4 k
        (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
        (distortedExtremalKerrPolarMetric4 b₂ a₀ N q') U₁ U₂ ψ := by
  intro hψ
  have hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z := fun z hz =>
    ((hψ.contDiff.of_le (le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2)
      (WithTop.coe_le_coe.mpr hk))).contDiffAt
      (hψ.isOpen_src.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨z₁, hz₁_mem, hz₁_hor, hz₁_2_ne, hψz₁_ne⟩ :=
    exists_off_pole_horizon_image hψ.isOpen_src hz₀_mem hz₀_hor hψ_diff hψ.jacobian_det_ne_zero
  let x₁ : Vec4 :=
    stereoToCylX4 b₁ z₁ + (if 0 < z₁ 2 then (0 : ℝ) else Real.pi) • basisVec4 3
  obtain ⟨hx₁_abs, hcyl_x₁⟩ := cylToStereo4_right_inv_of_ne_zeroX b₁ hz₁_2_ne
  have hx₁_hor : x₁ ∈ nhekHorizon4 :=
    ⟨by dsimp [x₁]; split_ifs <;> simp [stereoToCylX4, hz₁_hor, basisVec4_apply], hx₁_abs⟩
  have hx₁_dom : x₁ ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx₁_hor
  -- Choose target stereographic-to-cylindrical chart (`X ≠ 0` or `Y ≠ 0`) around `ψ z₁`:
  have hψz₁_cases : (ψ z₁) 2 ≠ 0 ∨ (ψ z₁) 3 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hψz₁_ne; rw [hboth.1, hboth.2]; norm_num
  have hpull_polar_to_cyl :
      ∃ (Φ_dst : Vec4 → Vec4) (W_dst : Set Vec4),
        IsOpen W_dst ∧ ψ z₁ ∈ W_dst ∧ W_dst ⊆ U₂ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_dst W_dst ∧
        MapsTo Φ_dst W_dst (distortedExtremalKerrDomain4 a₀ N q') ∧
        (∀ w ∈ W_dst, (jacobianMat4 Φ_dst w).det ≠ 0) ∧
        (∀ w ∈ W_dst,
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') w =
            distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w) := by
    rcases hψz₁_cases with hw2 | hw3
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 2 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 2).continuous)
      refine ⟨stereoToCylX4 b₂, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw2⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylX4 b₂).mono Set.inter_subset_right,
        fun w ⟨hwU, hw2'⟩ => ?_, fun w ⟨_, hw2'⟩ => ?_, fun w ⟨hwU, hw2'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw2') (by linarith [sq_nonneg (w 3)]))
        refine ⟨by simpa [stereoToCylX4] using abs_stereoY_lt_one_of_ne hXY b₂, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylX4] using hB
      · rw [det_jacobianMat4_stereoToCylX4 b₂ hw2']
        exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero b₂))
          (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero (w 2) (w 3)))
      · have hpb := pullback_stereoToCylX4_eq b₂ (distortedExtremalKerrPolarData4 a₀ N q') hw2'
        rw [show distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w =
          stereoSym2OfPolarData4 b₂ (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylX4 b₂ w) 1) ((stereoToCylX4 b₂ w) 2) := by
          simpa [stereoToCylX4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 3 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 3).continuous)
      refine ⟨stereoToCylY4 b₂, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw3⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylY4 b₂).mono Set.inter_subset_right,
        fun w ⟨hwU, hw3'⟩ => ?_, fun w ⟨_, hw3'⟩ => ?_, fun w ⟨hwU, hw3'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw3') (by linarith [sq_nonneg (w 2)]))
        refine ⟨by simpa [stereoToCylY4] using abs_stereoY_lt_one_of_ne hXY b₂, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylY4] using hB
      · rw [det_jacobianMat4_stereoToCylY4 b₂ hw3']
        exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero b₂))
          (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero (w 2) (w 3)))
      · have hpb := pullback_stereoToCylY4_eq b₂ (distortedExtremalKerrPolarData4 a₀ N q') hw3'
        rw [show distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w =
          stereoSym2OfPolarData4 b₂ (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylY4 b₂ w) 1) ((stereoToCylY4 b₂ w) 2) := by
          simpa [stereoToCylY4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
  obtain ⟨Φ_dst, W_dst, hW_dst_open, hψz₁_W, _, hΦ_cd, hΦ_maps, hΦ_det, hΦ_pb⟩ :=
    hpull_polar_to_cyl
  let U₁' : Set Vec4 := U₁ ∩ ψ ⁻¹' W_dst
  have hU₁'_open : IsOpen U₁' :=
    hψ.contDiff.continuousOn.isOpen_inter_preimage hψ.isOpen_src hW_dst_open
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hcyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 b₁) (distortedExtremalKerrDomain4 a₀ N q) :=
    (contDiffOn_cylToStereo4 b₁).mono fun _ hu => hu.1
  let W_src : Set Vec4 := distortedExtremalKerrDomain4 a₀ N q ∩ (cylToStereo4 b₁) ⁻¹' U₁'
  have hW_src_open : IsOpen W_src :=
    hcyl_cd.continuousOn.isOpen_inter_preimage hvac₁.isOpen_domain hU₁'_open
  have hx₁_W_src : x₁ ∈ W_src :=
    ⟨hx₁_dom, by show cylToStereo4 b₁ x₁ ∈ U₁ ∩ ψ ⁻¹' W_dst; rw [hcyl_x₁]; exact ⟨hz₁_mem, hψz₁_W⟩⟩
  let Ψ : Vec4 → Vec4 := Φ_dst ∘ ψ ∘ cylToStereo4 b₁
  refine distortedExtremalKerr_not_unmarked_isometric hk ha₀ hN hne hne_flip hx₁_hor hx₁_W_src
    Set.inter_subset_left (Subset.refl _) Ψ ?_
  have hmaps_cyl : MapsTo (cylToStereo4 b₁) W_src U₁ := fun u hu => hu.2.1
  have hmaps_ψ : MapsTo (ψ ∘ cylToStereo4 b₁) W_src W_dst := fun u hu => hu.2.2
  have hΨ_cd : ContDiffOn ℝ k Ψ W_src :=
    ((hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (hψ.contDiff.mono Set.inter_subset_left) (fun _ hz => hz.2)).comp
      ((hcyl_cd.mono Set.inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun _ hu => hu.2)
  refine
    { isOpen_src := hW_src_open
      isOpen_dst := (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q').isOpen_domain
      contDiff := hΨ_cd
      mapsTo := fun u hu => hΦ_maps (hmaps_ψ hu)
      jacobian_det_ne_zero := fun u hu => ?_
      pullback_metric := fun u hu => ?_ }
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b₁) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b₁ u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b₁ u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change (jacobianMat4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b₁)) u).det ≠ 0
    rw [jacobianMat4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b₁) hd_Φ (hd_ψ.comp u hd_cyl),
      jacobianMat4_comp hd_ψ hd_cyl, Matrix.det_mul, Matrix.det_mul]
    refine mul_ne_zero (hΦ_det _ (hmaps_ψ hu))
      (mul_ne_zero (hψ.jacobian_det_ne_zero _ (hmaps_cyl hu)) ?_)
    rw [det_jacobianMat4_cylToStereo4 b₁ hu.1.1]
    have hlt := abs_lt.mp hu.1.1
    have h1py_pos : 0 < 1 + poleSign b₁ * u 2 := by
      dsimp [poleSign]; cases b₁ <;> simp <;> linarith
    exact div_ne_zero (neg_ne_zero.mpr (poleSign_ne_zero b₁))
      (pow_ne_zero 2 (ne_of_gt h1py_pos))
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b₁) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b₁ u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b₁ u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change pullbackSym2_4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b₁)) _ u = _
    rw [pullbackSym2_4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b₁) hd_Φ (hd_ψ.comp u hd_cyl),
      pullbackSym2_4_comp hd_ψ hd_cyl]
    have hinner : pullbackSym2_4 ψ
        (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q')) (cylToStereo4 b₁ u) =
        distortedExtremalKerrPolarMetric4 b₁ a₀ N q (cylToStereo4 b₁ u) := by
      rw [show pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
          (cylToStereo4 b₁ u) =
        (jacobianMat4 ψ (cylToStereo4 b₁ u)).transpose *
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') (ψ (cylToStereo4 b₁ u)) *
          jacobianMat4 ψ (cylToStereo4 b₁ u) from rfl,
        hΦ_pb (ψ (cylToStereo4 b₁ u)) (hmaps_ψ hu)]
      exact hψ.pullback_metric _ (hmaps_cyl hu)
    change (jacobianMat4 (cylToStereo4 b₁) u).transpose *
      (pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
        (cylToStereo4 b₁ u)) *
      jacobianMat4 (cylToStereo4 b₁) u = _
    rw [hinner]
    change pullbackSym2_4 (cylToStereo4 b₁)
      (distortedExtremalKerrPolarMetric4 b₁ a₀ N q) u = _
    rw [distortedExtremalKerrPolarMetric4,
      pullback_cylToStereo4_eq b₁ (distortedExtremalKerrPolarData4 a₀ N q) hu.1.1]
    have hB : dekBs a₀ N q (u 1) (u 2) ≠ 0 := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact ne_of_gt hu.1.2
    exact cylSym2_distortedExtremalKerrPolarData4_eq hB

/-- **Same-chart `S²` polar-chart unmarked orientation-preserving local `C²` non-isometry**:
On either stereographic chart `b : Bool` (including around the North or South pole `(v₀, 0, 0, 0)`),
no unmarked orientation-preserving local `C^k` (`(2 : ℕ∞) ≤ k`, `det(Dψ) > 0`)
diffeomorphism-isometry exists between distinct multipole sequences `q ≠ q'` on `Icc 2 N`
(separating even odd-multipole reflection twins `q' = parityFlipMultipoles q`). -/
theorem distortedExtremalKerrPolarMetric4_not_oriented_unmarked_isometric
    (b : Bool) {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {z₀ : Vec4} (hz₀_hor : z₀ 1 = 0)
    {U₁ U₂ : Set Vec4} (hz₀_mem : z₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedIsometry4 k
        (distortedExtremalKerrPolarMetric4 b a₀ N q)
        (distortedExtremalKerrPolarMetric4 b a₀ N q') U₁ U₂ ψ := by
  intro hψ
  have hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z := fun z hz =>
    ((hψ.contDiff.of_le (le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2)
      (WithTop.coe_le_coe.mpr hk))).contDiffAt
      (hψ.isOpen_src.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨z₁, hz₁_mem, hz₁_hor, hz₁_2_ne, hψz₁_ne⟩ :=
    exists_off_pole_horizon_image hψ.isOpen_src hz₀_mem hz₀_hor hψ_diff
      (fun z hz => ne_of_gt (hψ.jacobian_det_pos z hz))
  let x₁ : Vec4 :=
    stereoToCylX4 b z₁ + (if 0 < z₁ 2 then (0 : ℝ) else Real.pi) • basisVec4 3
  obtain ⟨hx₁_abs, hcyl_x₁⟩ := cylToStereo4_right_inv_of_ne_zeroX b hz₁_2_ne
  have hx₁_hor : x₁ ∈ nhekHorizon4 :=
    ⟨by dsimp [x₁]; split_ifs <;> simp [stereoToCylX4, hz₁_hor, basisVec4_apply], hx₁_abs⟩
  have hx₁_dom : x₁ ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx₁_hor
  have hψz₁_cases : (ψ z₁) 2 ≠ 0 ∨ (ψ z₁) 3 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hψz₁_ne; rw [hboth.1, hboth.2]; norm_num
  have hpull_polar_to_cyl :
      ∃ (Φ_dst : Vec4 → Vec4) (W_dst : Set Vec4),
        IsOpen W_dst ∧ ψ z₁ ∈ W_dst ∧ W_dst ⊆ U₂ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_dst W_dst ∧
        MapsTo Φ_dst W_dst (distortedExtremalKerrDomain4 a₀ N q') ∧
        (∀ w ∈ W_dst, 0 < (-poleSign b) * (jacobianMat4 Φ_dst w).det) ∧
        (∀ w ∈ W_dst,
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') w =
            distortedExtremalKerrPolarMetric4 b a₀ N q' w) := by
    rcases hψz₁_cases with hw2 | hw3
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 2 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 2).continuous)
      refine ⟨stereoToCylX4 b, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw2⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylX4 b).mono Set.inter_subset_right,
        fun w ⟨hwU, hw2'⟩ => ?_, fun w ⟨_, hw2'⟩ => ?_, fun w ⟨hwU, hw2'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw2') (by linarith [sq_nonneg (w 3)]))
        refine ⟨by simpa [stereoToCylX4] using abs_stereoY_lt_one_of_ne hXY b, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylX4] using hB
      · rw [det_jacobianMat4_stereoToCylX4 b hw2']
        have hnum : (-poleSign b) * (-4 * poleSign b) = 4 := by
          have hsq := poleSign_sq b; linear_combination 4 * hsq
        rw [mul_div_assoc', hnum]
        exact div_pos (by norm_num) (pow_pos (one_add_sq_add_sq_pos (w 2) (w 3)) 2)
      · have hpb := pullback_stereoToCylX4_eq b (distortedExtremalKerrPolarData4 a₀ N q') hw2'
        rw [show distortedExtremalKerrPolarMetric4 b a₀ N q' w =
          stereoSym2OfPolarData4 b (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylX4 b w) 1) ((stereoToCylX4 b w) 2) := by
          simpa [stereoToCylX4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 3 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 3).continuous)
      refine ⟨stereoToCylY4 b, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw3⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylY4 b).mono Set.inter_subset_right,
        fun w ⟨hwU, hw3'⟩ => ?_, fun w ⟨_, hw3'⟩ => ?_, fun w ⟨hwU, hw3'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw3') (by linarith [sq_nonneg (w 2)]))
        refine ⟨by simpa [stereoToCylY4] using abs_stereoY_lt_one_of_ne hXY b, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylY4] using hB
      · rw [det_jacobianMat4_stereoToCylY4 b hw3']
        have hnum : (-poleSign b) * (-4 * poleSign b) = 4 := by
          have hsq := poleSign_sq b; linear_combination 4 * hsq
        rw [mul_div_assoc', hnum]
        exact div_pos (by norm_num) (pow_pos (one_add_sq_add_sq_pos (w 2) (w 3)) 2)
      · have hpb := pullback_stereoToCylY4_eq b (distortedExtremalKerrPolarData4 a₀ N q') hw3'
        rw [show distortedExtremalKerrPolarMetric4 b a₀ N q' w =
          stereoSym2OfPolarData4 b (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylY4 b w) 1) ((stereoToCylY4 b w) 2) := by
          simpa [stereoToCylY4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
  obtain ⟨Φ_dst, W_dst, hW_dst_open, hψz₁_W, _, hΦ_cd, hΦ_maps, hΦ_det_sign, hΦ_pb⟩ :=
    hpull_polar_to_cyl
  let U₁' : Set Vec4 := U₁ ∩ ψ ⁻¹' W_dst
  have hU₁'_open : IsOpen U₁' :=
    hψ.contDiff.continuousOn.isOpen_inter_preimage hψ.isOpen_src hW_dst_open
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hcyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 b) (distortedExtremalKerrDomain4 a₀ N q) :=
    (contDiffOn_cylToStereo4 b).mono fun _ hu => hu.1
  let W_src : Set Vec4 := distortedExtremalKerrDomain4 a₀ N q ∩ (cylToStereo4 b) ⁻¹' U₁'
  have hW_src_open : IsOpen W_src :=
    hcyl_cd.continuousOn.isOpen_inter_preimage hvac₁.isOpen_domain hU₁'_open
  have hx₁_W_src : x₁ ∈ W_src :=
    ⟨hx₁_dom, by show cylToStereo4 b x₁ ∈ U₁ ∩ ψ ⁻¹' W_dst; rw [hcyl_x₁]; exact ⟨hz₁_mem, hψz₁_W⟩⟩
  let Ψ : Vec4 → Vec4 := Φ_dst ∘ ψ ∘ cylToStereo4 b
  refine distortedExtremalKerr_not_oriented_unmarked_isometric hk ha₀ hN hne hx₁_hor hx₁_W_src
    Set.inter_subset_left (Subset.refl _) Ψ ?_
  have hmaps_cyl : MapsTo (cylToStereo4 b) W_src U₁ := fun u hu => hu.2.1
  have hmaps_ψ : MapsTo (ψ ∘ cylToStereo4 b) W_src W_dst := fun u hu => hu.2.2
  have hΨ_cd : ContDiffOn ℝ k Ψ W_src :=
    ((hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (hψ.contDiff.mono Set.inter_subset_left) (fun _ hz => hz.2)).comp
      ((hcyl_cd.mono Set.inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun _ hu => hu.2)
  refine
    { isOpen_src := hW_src_open
      isOpen_dst := (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q').isOpen_domain
      contDiff := hΨ_cd
      mapsTo := fun u hu => hΦ_maps (hmaps_ψ hu)
      jacobian_det_pos := fun u hu => ?_
      pullback_metric := fun u hu => ?_ }
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change 0 < (jacobianMat4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b)) u).det
    rw [jacobianMat4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b) hd_Φ (hd_ψ.comp u hd_cyl),
      jacobianMat4_comp hd_ψ hd_cyl, Matrix.det_mul, Matrix.det_mul,
      det_jacobianMat4_cylToStereo4 b hu.1.1]
    have hlt := abs_lt.mp hu.1.1
    have h1py_pos : 0 < 1 + poleSign b * u 2 := by
      dsimp [poleSign]; cases b <;> simp <;> linarith
    have hp1 : 0 < (-poleSign b) * (jacobianMat4 Φ_dst (ψ (cylToStereo4 b u))).det :=
      hΦ_det_sign _ (hmaps_ψ hu)
    have hp2 : 0 < (jacobianMat4 ψ (cylToStereo4 b u)).det :=
      hψ.jacobian_det_pos _ (hmaps_cyl hu)
    have hp3 : 0 < (1 : ℝ) / (1 + poleSign b * u 2) ^ 2 :=
      div_pos (by norm_num) (pow_pos h1py_pos 2)
    have hrew : (jacobianMat4 Φ_dst ((ψ ∘ cylToStereo4 b) u)).det *
        ((jacobianMat4 ψ (cylToStereo4 b u)).det *
          (-poleSign b / (1 + poleSign b * u 2) ^ 2)) =
        ((-poleSign b) * (jacobianMat4 Φ_dst (ψ (cylToStereo4 b u))).det) *
        (jacobianMat4 ψ (cylToStereo4 b u)).det *
        ((1 : ℝ) / (1 + poleSign b * u 2) ^ 2) := by
      dsimp only [Function.comp_apply]; ring
    rw [hrew]
    exact mul_pos (mul_pos hp1 hp2) hp3
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change pullbackSym2_4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b)) _ u = _
    rw [pullbackSym2_4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b) hd_Φ (hd_ψ.comp u hd_cyl),
      pullbackSym2_4_comp hd_ψ hd_cyl]
    have hinner : pullbackSym2_4 ψ
        (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q')) (cylToStereo4 b u) =
        distortedExtremalKerrPolarMetric4 b a₀ N q (cylToStereo4 b u) := by
      rw [show pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
          (cylToStereo4 b u) =
        (jacobianMat4 ψ (cylToStereo4 b u)).transpose *
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') (ψ (cylToStereo4 b u)) *
          jacobianMat4 ψ (cylToStereo4 b u) from rfl,
        hΦ_pb (ψ (cylToStereo4 b u)) (hmaps_ψ hu)]
      exact hψ.pullback_metric _ (hmaps_cyl hu)
    change (jacobianMat4 (cylToStereo4 b) u).transpose *
      (pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
        (cylToStereo4 b u)) *
      jacobianMat4 (cylToStereo4 b) u = _
    rw [hinner]
    change pullbackSym2_4 (cylToStereo4 b)
      (distortedExtremalKerrPolarMetric4 b a₀ N q) u = _
    rw [distortedExtremalKerrPolarMetric4,
      pullback_cylToStereo4_eq b (distortedExtremalKerrPolarData4 a₀ N q) hu.1.1]
    have hB : dekBs a₀ N q (u 1) (u 2) ≠ 0 := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact ne_of_gt hu.1.2
    exact cylSym2_distortedExtremalKerrPolarData4_eq hB


/-! #### 2.5 Global two-chart `S²` polar equatorial-reflection isometry across both poles -/

lemma stereoY_not (isNorth : Bool) (X Y : ℝ) :
    stereoY (!isNorth) X Y = -stereoY isNorth X Y := by
  cases isNorth <;> simp [stereoY, poleSign] <;> ring

lemma stereoToCylX4_not_eq_equatorialReflect4 (isNorth : Bool) (z : Vec4) :
    stereoToCylX4 (!isNorth) z = equatorialReflect4 (stereoToCylX4 isNorth z) := by
  ext μ
  fin_cases μ <;> simp [stereoToCylX4, equatorialReflect4, stereoY_not]

lemma stereoToCylY4_not_eq_equatorialReflect4 (isNorth : Bool) (z : Vec4) :
    stereoToCylY4 (!isNorth) z = equatorialReflect4 (stereoToCylY4 isNorth z) := by
  ext μ
  fin_cases μ <;> simp [stereoToCylY4, equatorialReflect4, stereoY_not]

private lemma hadamardQuotY2_neg_symm {f ft : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hft : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ft))
    (h1 : ∀ r, f r 1 = 0) (hm1 : ∀ r, f r (-1) = 0)
    (hsym : ∀ r y, ft r (-y) = f r y) (r y : ℝ) :
    hadamardQuotY2 ft r (-y) = hadamardQuotY2 f r y := by
  have h1' : ∀ r', ft r' 1 = 0 := fun r' => by
    have h := hsym r' (-1)
    rw [neg_neg] at h
    rw [h, hm1 r']
  have hm1' : ∀ r', ft r' (-1) = 0 := fun r' => by
    rw [hsym r' 1, h1 r']
  have hoff : ∀ s : ℝ, 1 - s ^ 2 ≠ 0 → hadamardQuotY2 ft r (-s) = hadamardQuotY2 f r s := by
    intro s hs
    apply mul_left_cancel₀ hs
    have lhs := one_sub_sq_mul_hadamardQuotY2 hft h1' hm1' r (-s)
    have rhs := one_sub_sq_mul_hadamardQuotY2 hf h1 hm1 r s
    simp only [even_two.neg_pow] at lhs
    rw [lhs, hsym r s, rhs]
  by_cases hy : 1 - y ^ 2 = 0
  · have hy2 : y ^ 2 = 1 := by linarith
    let u : ℕ → ℝ := fun m => y * (1 - 1 / ((m : ℝ) + 2))
    have hu_off : ∀ m : ℕ, 1 - (u m) ^ 2 ≠ 0 := by
      intro m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlt1 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hm_pos]; linarith
      have hlt2 : 1 - 1 / ((m : ℝ) + 2) < 1 :=
        sub_lt_self 1 (div_pos one_pos hm_pos)
      have hsq_lt : (u m) ^ 2 < 1 := by
        dsimp [u]; rw [mul_pow, hy2, one_mul]
        nlinarith
      linarith
    have hu_tend : Tendsto u atTop (𝓝 y) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have h :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun m => ?_
        dsimp
        push_cast
        ring
      have h1_t : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      have hm_t : Tendsto u atTop (𝓝 (y * (1 - 0))) :=
        (tendsto_const_nhds (x := y)).mul h1_t
      simpa using hm_t
    have hc_lhs : Continuous (fun s : ℝ => hadamardQuotY2 ft r (-s)) :=
      (contDiff_hadamardQuotY2 hft).continuous.comp (continuous_const.prodMk continuous_neg)
    have hc_rhs : Continuous (fun s : ℝ => hadamardQuotY2 f r s) :=
      (contDiff_hadamardQuotY2 hf).continuous.comp (continuous_const.prodMk continuous_id)
    exact tendsto_nhds_unique
      ((hc_lhs.tendsto y).comp hu_tend)
      (((hc_rhs.tendsto y).comp hu_tend).congr fun m => (hoff (u m) (hu_off m)).symm)
  · exact hoff y hy

/-- Pointwise polar-chart equatorial-reflection identity across all of `ℝ⁴` (including both North
and South poles `(X, Y) = (0, 0)`): swapping `b ↦ !b` and flipping odd multipoles
`q ↦ parityFlipMultipoles q` leaves the stereographic polar metric identically invariant. -/
theorem distortedExtremalKerrPolarMetric4_parityFlip
    (b : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q) z =
      distortedExtremalKerrPolarMetric4 b a₀ N q z := by
  let r : ℝ := z 1
  let y : ℝ := stereoY b (z 2) (z 3)
  have hy_not : stereoY (!b) (z 2) (z 3) = -y := stereoY_not b (z 2) (z 3)
  obtain ⟨_, hEVs, hBs, hDen, h00, h01, _, h11, _, _⟩ :=
    dekBlocks_parityFlip a₀ N q r y
  have hQ03 :
      hadamardQuotY2 (dekF03 a₀ N (parityFlipMultipoles q)) r (-y) =
        hadamardQuotY2 (dekF03 a₀ N q) r y :=
    hadamardQuotY2_neg_symm (contDiff_dekF03_2d a₀ N q)
      (contDiff_dekF03_2d a₀ N (parityFlipMultipoles q))
      (fun s => (dekF03_pole_zero a₀ N q s).1) (fun s => (dekF03_pole_zero a₀ N q s).2)
      (fun s t => (dekBlocks_parityFlip a₀ N q s t).2.2.2.2.2.2.1) r y
  have hQ13 :
      hadamardQuotY2 (dekF13 a₀ N (parityFlipMultipoles q)) r (-y) =
        hadamardQuotY2 (dekF13 a₀ N q) r y :=
    hadamardQuotY2_neg_symm (contDiff_dekF13_2d a₀ N q)
      (contDiff_dekF13_2d a₀ N (parityFlipMultipoles q))
      (fun s => (dekF13_pole_zero a₀ N q s).1) (fun s => (dekF13_pole_zero a₀ N q s).2)
      (fun s t => (dekBlocks_parityFlip a₀ N q s t).2.2.2.2.2.2.2.2.1) r y
  have hQ33 :
      hadamardQuotY2 (dekF33 a₀ N (parityFlipMultipoles q)) r (-y) =
        hadamardQuotY2 (dekF33 a₀ N q) r y :=
    hadamardQuotY2_neg_symm (contDiff_dekF33_2d a₀ N q)
      (contDiff_dekF33_2d a₀ N (parityFlipMultipoles q))
      (fun s => (dekF33_pole_zero a₀ N q s).1) (fun s => (dekF33_pole_zero a₀ N q s).2)
      (fun s t => (dekBlocks_parityFlip a₀ N q s t).2.2.2.2.2.2.2.2.2) r y
  have hCone_sym :
      ∀ s t : ℝ, dekConeDelta a₀ N (parityFlipMultipoles q) s (-t) = dekConeDelta a₀ N q s t := by
    intro s t
    have hb := dekBlocks_parityFlip a₀ N q s t
    have h33_st :
        hadamardQuotY2 (dekF33 a₀ N (parityFlipMultipoles q)) s (-t) =
          hadamardQuotY2 (dekF33 a₀ N q) s t :=
      hadamardQuotY2_neg_symm (contDiff_dekF33_2d a₀ N q)
        (contDiff_dekF33_2d a₀ N (parityFlipMultipoles q))
        (fun u => (dekF33_pole_zero a₀ N q u).1) (fun u => (dekF33_pole_zero a₀ N q u).2)
        (fun u v => (dekBlocks_parityFlip a₀ N q u v).2.2.2.2.2.2.2.2.2) s t
    unfold dekConeDelta
    rw [hb.2.2.1, hb.2.1, h33_st]
  have hQCone :
      hadamardQuotY2 (dekConeDelta a₀ N (parityFlipMultipoles q)) r (-y) =
        hadamardQuotY2 (dekConeDelta a₀ N q) r y :=
    hadamardQuotY2_neg_symm (contDiff_dekConeDelta_2d a₀ N q)
      (contDiff_dekConeDelta_2d a₀ N (parityFlipMultipoles q))
      (fun s => (dekConeDelta_pole_zero a₀ N q s).1)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).2)
      hCone_sym r y
  have hQ_branch :
      (if !b then (distortedExtremalKerrPolarData4 a₀ N (parityFlipMultipoles q)).Qpos (z 1)
          (-stereoY b (z 2) (z 3))
       else (distortedExtremalKerrPolarData4 a₀ N (parityFlipMultipoles q)).Qneg (z 1)
          (-stereoY b (z 2) (z 3))) =
      (if b then (distortedExtremalKerrPolarData4 a₀ N q).Qpos (z 1) (stereoY b (z 2) (z 3))
       else (distortedExtremalKerrPolarData4 a₀ N q).Qneg (z 1) (stereoY b (z 2) (z 3))) := by
    change
      (if !b then (distortedExtremalKerrPolarData4 a₀ N (parityFlipMultipoles q)).Qpos r (-y)
       else (distortedExtremalKerrPolarData4 a₀ N (parityFlipMultipoles q)).Qneg r (-y)) =
      (if b then (distortedExtremalKerrPolarData4 a₀ N q).Qpos r y
       else (distortedExtremalKerrPolarData4 a₀ N q).Qneg r y)
    cases b <;>
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        distortedExtremalKerrPolarData4, hQCone, hDen] <;>
      ring
  unfold distortedExtremalKerrPolarMetric4 stereoSym2OfPolarData4
  dsimp only
  rw [stereoY_not b (z 2) (z 3), hQ_branch]
  dsimp only [r, y] at h00 h01 h11 hQ03 hQ13 hQ33 hDen
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [distortedExtremalKerrPolarData4, h00, h01, h11, hQ03, hQ13, hQ33, hDen]

lemma distortedExtremalKerrPolarDomain4_parityFlip
    (b : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    distortedExtremalKerrPolarDomain4 (!b) a₀ N (parityFlipMultipoles q) =
      distortedExtremalKerrPolarDomain4 b a₀ N q := by
  ext z
  simp only [distortedExtremalKerrPolarDomain4, Set.mem_ofPred, stereoY_not,
    (dekBlocks_parityFlip a₀ N q (z 1) (stereoY b (z 2) (z 3))).2.2.1]

/-- Global two-chart `S²` polar equatorial-reflection isometry (including both North and South poles
`(v, r, 0, 0)`): the coordinate identity `id : (v, r, X, Y) ↦ (v, r, X, Y)` from chart `b` to
opposite chart `!b` is an unmarked `C^∞` isometry from
`distortedExtremalKerrPolarMetric4 b a₀ N q` onto
`distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q)`. -/
theorem isLocalIsometry4_polarEquatorialReflect
    (b : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsLocalIsometry4 (⊤ : ℕ∞)
      (distortedExtremalKerrPolarMetric4 b a₀ N q)
      (distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q))
      (distortedExtremalKerrPolarDomain4 b a₀ N q)
      (distortedExtremalKerrPolarDomain4 (!b) a₀ N (parityFlipMultipoles q))
      id where
  isOpen_src := isOpen_distortedExtremalKerrPolarDomain4 b a₀ N q
  isOpen_dst := isOpen_distortedExtremalKerrPolarDomain4 (!b) a₀ N (parityFlipMultipoles q)
  contDiff := contDiff_id.contDiffOn
  mapsTo := by
    rw [distortedExtremalKerrPolarDomain4_parityFlip]
    exact mapsTo_id _
  jacobian_det_ne_zero := fun x _ => by
    have hJ : jacobianMat4 (id : Vec4 → Vec4) x = 1 := by
      ext i j
      simp [jacobianMat4, pderiv4_coord, Matrix.one_apply]
    rw [hJ, Matrix.det_one]
    exact one_ne_zero
  pullback_metric := fun x _ => by
    have hJ : jacobianMat4 (id : Vec4 → Vec4) x = 1 := by
      ext i j
      simp [jacobianMat4, pderiv4_coord, Matrix.one_apply]
    unfold pullbackSym2_4
    rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact distortedExtremalKerrPolarMetric4_parityFlip b a₀ N q x

end TruthMines.BlackHoleUniqueness
