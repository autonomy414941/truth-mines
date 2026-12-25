module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.Defs

/-!
# Timelike Vacuous `T`-Null Convexity, Sphere-Overlap Geometry, and Global Axis/Orbit Positivity

Establishes the foundational Stage I structural and geometric theorems for
`TruthMines.SmoothExtremalKerrUniqueness`:

1. **Vacuous Strict `T`-Null Convexity on `{g(T, T) < 0}`
   (`vacuous_strict_T_null_convex_on_timelike4`)**:
   Wherever `T` is strictly timelike (`g_x(T, T) < 0`), no nonzero `g_x`-null vector is
   `g_x`-orthogonal to `T(x)` (`eq_zero_of_timelike_orth_causal4`), so every `T`-invariant smooth
   function `f` with `df(x) ≠ 0` satisfies `IsStrictlyTNullConvexAt4 g T f x`.
2. **Euclidean Sphere-Projection Overlap Contraction
   (`sphere_proj_ball_inter_mem_ball3`, `euclidNormSq3_gt_of_ball_on_sphere3`,
   `sphere_proj_ball_inter_mem_inner_ball3`)**:
   If two open balls centered at `c₁, c₂` on `{‖c - u₀‖ = r}` (`r > 0`) intersect, their
   intersection meets the open inner ball `{‖v - u₀‖ < r}` (and `{r_min < ‖v - u₀‖ < r}` whenever
   `δ₁ ≤ r - r_min`).
3. **Connectedness of `S.Q` & Uniform Inner Horizon Annulus Coverage
   (`isConnected_exteriorBall3`, `isConnected_Q4`, `exists_inner_annulus_sub_collar4`)**:
   Proves connectedness of `S.Q = S.Ψ₃ '' exteriorBall3 1` and existence of `R_init ∈ (1, 2)` whose
   open inner annulus `{u : Vec3 | 1 < ‖u‖ ∧ ‖u‖ < R_init}` maps into `W_col' ∩ S.Q`.
4. **Unipotent Null-Rotation Exclusion of Ergosurface Fixed Points
   (`ergosurface_killing_ne_zero4`)**:
   Proves unconditionally that an effective `2π`-periodic Killing flow `(Z, Φ)` commuting with `T`
   on an open connected domain `ℝ × W ⊆ S.exteriorDomain` cannot vanish at any point
   `x ∈ (ℝ × W) ∩ S.ergosurface`.
5. **Assembly of `GlobalSmoothExteriorAxisymmetry4`
   (`globalSmoothExteriorAxisymmetry_of_global_periodic_flow`)**:
   Combines `IsAdmissibleErgoregionKillingExt4` at `W = S.toExterior.Q` with
   `ergosurface_killing_ne_zero4` to upgrade any global `2π`-periodic exterior extension `(Z, Φ)`
   to `GlobalSmoothExteriorAxisymmetry4 S`, together with `{Z = 0} ⊆ {g(T, T) < 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Vacuous strict `T`-null convexity on the outer timelike region `{g(T, T) < 0}` -/

/-- At any point `x` where `g x` is Lorentzian and `T x` is strictly timelike (`g_x(T, T) < 0`),
every `T`-invariant scalar function `f` with nonvanishing gradient at `x` is strictly `T`-null
convex at `x` (`IsStrictlyTNullConvexAt4 g T f x`), because no nonzero null vector is orthogonal to
a timelike vector (`eq_zero_of_timelike_orth_causal4`). -/
theorem vacuous_strict_T_null_convex_on_timelike4
    {g : Sym2Field4} {T : VecField4} {f : Vec4 → ℝ} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x))
    (htime : quadForm4 (g x) (T x) < 0)
    (hstat : dirDeriv4 f x (T x) = 0)
    (hgrad : ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) :
    IsStrictlyTNullConvexAt4 g T f x := by
  refine ⟨hstat, hgrad, ?_⟩
  intro u hu_ne _ hu_null hu_orth
  exfalso
  exact hu_ne (eq_zero_of_timelike_orth_causal4 hlor htime (le_of_eq hu_null) hu_orth)

/-! ### 2. Euclidean sphere-projection ball-overlap contraction on `Vec3` -/

private lemma euclidNormSq3_sub_expand (a b : Vec3) :
    euclidNormSq3 (a - b) =
      euclidNormSq3 a + euclidNormSq3 b - 2 * ∑ i : Fin 3, a i * b i := by
  unfold euclidNormSq3
  simp only [Pi.sub_apply, Fin.sum_univ_three]
  ring

private lemma sphere_radial_proj_dist_le3
    {a b : Vec3} {r R_w : ℝ} (hr : 0 < r) (hR : r ≤ R_w)
    (ha : euclidNormSq3 a = R_w ^ 2) (hb : euclidNormSq3 b = r ^ 2) :
    euclidNormSq3 ((r / R_w) • a - b) ≤ euclidNormSq3 (a - b) := by
  have hR_pos : 0 < R_w := lt_of_lt_of_le hr hR
  have hR_ne : R_w ≠ 0 := ne_of_gt hR_pos
  have hlhs : euclidNormSq3 ((r / R_w) • a - b) =
      2 * r ^ 2 - 2 * (r / R_w) * ∑ i : Fin 3, a i * b i := by
    rw [euclidNormSq3_sub_expand, euclidNormSq3_smul, ha, hb]
    have hsum : (∑ i : Fin 3, ((r / R_w) • a) i * b i) =
        (r / R_w) * ∑ i : Fin 3, a i * b i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    field_simp [hR_ne]
    ring
  have hrhs := euclidNormSq3_sub_expand a b
  rw [ha, hb] at hrhs
  have hident : R_w * (euclidNormSq3 (a - b) - euclidNormSq3 ((r / R_w) • a - b)) =
      (R_w - r) * (euclidNormSq3 (a - b) + r * (R_w - r)) := by
    rw [hlhs, hrhs]
    field_simp [hR_ne]
    ring
  have hnn : 0 ≤ (R_w - r) * (euclidNormSq3 (a - b) + r * (R_w - r)) := by
    refine mul_nonneg (sub_nonneg.mpr hR) (add_nonneg (euclidNormSq3_nonneg _) ?_)
    exact mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hR)
  have hdiff_nn : 0 ≤ euclidNormSq3 (a - b) - euclidNormSq3 ((r / R_w) • a - b) := by
    by_contra hneg
    push Not at hneg
    have : R_w * (euclidNormSq3 (a - b) - euclidNormSq3 ((r / R_w) • a - b)) < 0 :=
      mul_neg_of_pos_of_neg hR_pos hneg
    linarith
  linarith

/-- If `c₁, c₂` lie on `{v : Vec3 | euclidNormSq3 (v - u₀) = r²}` (`0 < r`) and the open balls
`{euclidNormSq3 (v - c₁) < δ₁²}` and `{euclidNormSq3 (v - c₂) < δ₂²}` intersect at `w`, then they
intersect strictly inside `{v : Vec3 | euclidNormSq3 (v - u₀) < r²}`. -/
theorem sphere_proj_ball_inter_mem_ball3
    {u₀ c₁ c₂ w : Vec3} {r δ₁ δ₂ : ℝ}
    (hr_pos : 0 < r)
    (hc₁ : euclidNormSq3 (c₁ - u₀) = r ^ 2)
    (hc₂ : euclidNormSq3 (c₂ - u₀) = r ^ 2)
    (hw₁ : euclidNormSq3 (w - c₁) < δ₁ ^ 2)
    (hw₂ : euclidNormSq3 (w - c₂) < δ₂ ^ 2) :
    ∃ v : Vec3,
      euclidNormSq3 (v - u₀) < r ^ 2 ∧
      euclidNormSq3 (v - c₁) < δ₁ ^ 2 ∧
      euclidNormSq3 (v - c₂) < δ₂ ^ 2 := by
  have hex_le : ∃ w₀ : Vec3,
      euclidNormSq3 (w₀ - u₀) ≤ r ^ 2 ∧
      euclidNormSq3 (w₀ - c₁) < δ₁ ^ 2 ∧
      euclidNormSq3 (w₀ - c₂) < δ₂ ^ 2 := by
    by_cases hle : euclidNormSq3 (w - u₀) ≤ r ^ 2
    · exact ⟨w, hle, hw₁, hw₂⟩
    · push Not at hle
      let R_w : ℝ := euclidNorm3 (w - u₀)
      have hRw_sq : euclidNormSq3 (w - u₀) = R_w ^ 2 := (sq_euclidNorm3 (w - u₀)).symm
      have hr_lt_Rw : r < R_w := by
        nlinarith [euclidNorm3_nonneg (w - u₀), hr_pos, hle, hRw_sq]
      let w_p : Vec3 := u₀ + (r / R_w) • (w - u₀)
      have hwp_sub : w_p - u₀ = (r / R_w) • (w - u₀) := by simp [w_p]
      have hwp_c1 : w_p - c₁ = (r / R_w) • (w - u₀) - (c₁ - u₀) := by
        ext i; simp [w_p]; ring
      have hwp_c2 : w_p - c₂ = (r / R_w) • (w - u₀) - (c₂ - u₀) := by
        ext i; simp [w_p]; ring
      have hwc1 : w - c₁ = (w - u₀) - (c₁ - u₀) := by ext i; simp
      have hwc2 : w - c₂ = (w - u₀) - (c₂ - u₀) := by ext i; simp
      refine ⟨w_p, ?_, ?_, ?_⟩
      · rw [hwp_sub, euclidNormSq3_smul, hRw_sq]
        have hRw_ne : R_w ≠ 0 := ne_of_gt (lt_trans hr_pos hr_lt_Rw)
        have : (r / R_w) ^ 2 * R_w ^ 2 = r ^ 2 := by field_simp [hRw_ne]
        linarith
      · rw [hwp_c1]
        refine lt_of_le_of_lt
          (sphere_radial_proj_dist_le3 hr_pos (le_of_lt hr_lt_Rw) hRw_sq hc₁) ?_
        rwa [← hwc1]
      · rw [hwp_c2]
        refine lt_of_le_of_lt
          (sphere_radial_proj_dist_le3 hr_pos (le_of_lt hr_lt_Rw) hRw_sq hc₂) ?_
        rwa [← hwc2]
  obtain ⟨w₀, hw₀_le, hw₀_1, hw₀_2⟩ := hex_le
  by_cases hlt : euclidNormSq3 (w₀ - u₀) < r ^ 2
  · exact ⟨w₀, hlt, hw₀_1, hw₀_2⟩
  · have heq : euclidNormSq3 (w₀ - u₀) = r ^ 2 := le_antisymm hw₀_le (not_lt.mp hlt)
    let γ : ℝ → Vec3 := fun t => u₀ + t • (w₀ - u₀)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ1 : γ 1 = w₀ := by simp [γ]
    have h1_ev : ∀ᶠ t in nhds (1 : ℝ), euclidNormSq3 (γ t - c₁) < δ₁ ^ 2 := by
      have hc : Continuous (fun t : ℝ => euclidNormSq3 (γ t - c₁)) :=
        continuous_euclidNormSq3.comp (hγ_cont.sub continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by rw [hγ1]; exact Iio_mem_nhds hw₀_1)
    have h2_ev : ∀ᶠ t in nhds (1 : ℝ), euclidNormSq3 (γ t - c₂) < δ₂ ^ 2 := by
      have hc : Continuous (fun t : ℝ => euclidNormSq3 (γ t - c₂)) :=
        continuous_euclidNormSq3.comp (hγ_cont.sub continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by rw [hγ1]; exact Iio_mem_nhds hw₀_2)
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
    let η : ℝ := min (1 / 2 : ℝ) (ε / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    let t₀ : ℝ := 1 - η
    have ht₀_dist : dist t₀ 1 < ε := by
      rw [Real.dist_eq, show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨γ t₀, ?_, (hε_ball ht₀_dist).1, (hε_ball ht₀_dist).2⟩
    have hsub : γ t₀ - u₀ = t₀ • (w₀ - u₀) := by simp [γ]
    rw [hsub, euclidNormSq3_smul, heq]
    have ht₀_sq : t₀ ^ 2 < 1 := by nlinarith [hη_pos, hη_le]
    nlinarith [ht₀_sq, sq_pos_of_pos hr_pos]

/-- Reverse triangle lower bound on `Vec3`: if `euclidNormSq3 (c₁ - u₀) = r²` (`0 ≤ r_min < r`),
`0 < δ₁ ≤ r - r_min`, and `euclidNormSq3 (v - c₁) < δ₁²`, then `r_min² < euclidNormSq3 (v - u₀)`. -/
lemma euclidNormSq3_gt_of_ball_on_sphere3
    {u₀ c₁ v : Vec3} {r_min r δ₁ : ℝ}
    (hr_min_nn : 0 ≤ r_min) (hr_min_lt : r_min < r)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ r - r_min)
    (hc₁ : euclidNormSq3 (c₁ - u₀) = r ^ 2)
    (hv : euclidNormSq3 (v - c₁) < δ₁ ^ 2) :
    r_min ^ 2 < euclidNormSq3 (v - u₀) := by
  have hr_pos : 0 < r := lt_of_le_of_lt hr_min_nn hr_min_lt
  let a : Vec3 := c₁ - u₀
  let b : Vec3 := v - u₀
  let R_b : ℝ := euclidNorm3 b
  have hRb_nn : 0 ≤ R_b := euclidNorm3_nonneg b
  have hRb_sq : euclidNormSq3 b = R_b ^ 2 := (sq_euclidNorm3 b).symm
  have hba : euclidNormSq3 (b - a) < δ₁ ^ 2 := by
    have : b - a = v - c₁ := by ext i; simp [a, b]
    rwa [this]
  have hcs_sq : 0 ≤ ∑ i : Fin 3, (R_b * a i - r * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs_id : (∑ i : Fin 3, (R_b * a i - r * b i) ^ 2) =
      2 * r * R_b * (r * R_b - ∑ i : Fin 3, a i * b i) := by
    have ha_sum : (∑ i : Fin 3, a i ^ 2) = r ^ 2 := hc₁
    have hb_sum : (∑ i : Fin 3, b i ^ 2) = R_b ^ 2 := hRb_sq
    simp only [Fin.sum_univ_three] at ha_sum hb_sum ⊢
    nlinarith [ha_sum, hb_sum]
  have hdot_le : (∑ i : Fin 3, a i * b i) ≤ r * R_b := by
    by_cases hRb0 : R_b = 0
    · rw [hRb0, mul_zero]
      have hb0 : b = 0 := by
        apply (euclidNormSq3_eq_zero_iff b).mp
        rw [hRb_sq, hRb0]; ring
      rw [hb0]
      simp
    · have hRb_pos : 0 < R_b := lt_of_le_of_ne hRb_nn (Ne.symm hRb0)
      have h2rRb : 0 < 2 * r * R_b := by positivity
      rw [hcs_id] at hcs_sq
      have : 0 ≤ r * R_b - ∑ i : Fin 3, a i * b i :=
        nonneg_of_mul_nonneg_right hcs_sq h2rRb
      linarith
  have hdiff_sq : (r - R_b) ^ 2 < (r - r_min) ^ 2 := by
    have hexp := euclidNormSq3_sub_expand b a
    have hcomm : (∑ i : Fin 3, b i * a i) = ∑ i : Fin 3, a i * b i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hRb_sq, hc₁, hcomm] at hexp
    have h1 : (r - R_b) ^ 2 ≤ euclidNormSq3 (b - a) := by
      rw [hexp]; linarith
    have h2 : δ₁ ^ 2 ≤ (r - r_min) ^ 2 := by nlinarith [hδ₁_pos, hδ₁_le]
    linarith
  have hr_sub_lt : r - R_b < r - r_min := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ r - r_min := by linarith
    nlinarith
  have hgt : r_min < R_b := by linarith
  rw [hRb_sq]
  nlinarith [hr_min_nn, hgt]

/-- Combined shell contraction: when `0 ≤ r_min < r` and `0 < δ₁ ≤ r - r_min`, any intersecting
pair of open balls centered on `{‖c - u₀‖ = r}` meets `{r_min² < ‖v - u₀‖² < r²}`. -/
theorem sphere_proj_ball_inter_mem_inner_ball3
    {u₀ c₁ c₂ w : Vec3} {r_min r δ₁ δ₂ : ℝ}
    (hr_min_nn : 0 ≤ r_min) (hr_min_lt : r_min < r)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ r - r_min)
    (hc₁ : euclidNormSq3 (c₁ - u₀) = r ^ 2)
    (hc₂ : euclidNormSq3 (c₂ - u₀) = r ^ 2)
    (hw₁ : euclidNormSq3 (w - c₁) < δ₁ ^ 2)
    (hw₂ : euclidNormSq3 (w - c₂) < δ₂ ^ 2) :
    ∃ v : Vec3,
      r_min ^ 2 < euclidNormSq3 (v - u₀) ∧
      euclidNormSq3 (v - u₀) < r ^ 2 ∧
      euclidNormSq3 (v - c₁) < δ₁ ^ 2 ∧
      euclidNormSq3 (v - c₂) < δ₂ ^ 2 := by
  obtain ⟨v, hv_lt, hv₁, hv₂⟩ :=
    sphere_proj_ball_inter_mem_ball3 (lt_of_le_of_lt hr_min_nn hr_min_lt) hc₁ hc₂ hw₁ hw₂
  exact ⟨v, euclidNormSq3_gt_of_ball_on_sphere3 hr_min_nn hr_min_lt hδ₁_pos hδ₁_le hc₁ hv₁,
    hv_lt, hv₁, hv₂⟩

/-! ### 3. Connectedness of `exteriorBall3 R` and `S.Q`, and inner horizon annulus coverage -/

/-- Every Euclidean exterior ball `exteriorBall3 R = {u : Vec3 | R² < euclidNormSq3 u}` (`0 ≤ R`)
is connected (continuous image of `(R, ∞) × S²` under `(ρ, w) ↦ ρ • w`). -/
theorem isConnected_exteriorBall3 (R : ℝ) (hR : 0 ≤ R) :
    IsConnected (exteriorBall3 R) := by
  let P : Set (ℝ × Vec3) := Set.Ioi R ×ˢ unitSphere3
  have hP_conn : IsConnected P :=
    isConnected_Ioi.prod isPathConnected_unitSphere3.isConnected
  let φ : ℝ × Vec3 → Vec3 := fun p => p.1 • p.2
  have hφ_cont : Continuous φ := continuous_fst.smul continuous_snd
  have him : φ '' P = exteriorBall3 R := by
    ext u
    constructor
    · rintro ⟨⟨ρ, w⟩, ⟨hρ, hw⟩, rfl⟩
      dsimp only [φ, exteriorBall3, unitSphere3] at hw ⊢
      change R ^ 2 < euclidNormSq3 (ρ • w)
      rw [euclidNormSq3_smul, hw, mul_one]
      have hρ_gt : R < ρ := hρ
      nlinarith [hR, hρ_gt]
    · intro hu
      have hu_sq : R ^ 2 < euclidNormSq3 u := hu
      let ρ : ℝ := euclidNorm3 u
      have hρ_sq : ρ ^ 2 = euclidNormSq3 u := sq_euclidNorm3 u
      have hρ_nn : 0 ≤ ρ := euclidNorm3_nonneg u
      have hρ_gt : R < ρ := by nlinarith [hR, hρ_nn, hu_sq, hρ_sq]
      have hρ_pos : 0 < ρ := lt_of_le_of_lt hR hρ_gt
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
      refine ⟨(ρ, ρ⁻¹ • u), ⟨hρ_gt, ?_⟩, ?_⟩
      · change euclidNormSq3 (ρ⁻¹ • u) = 1
        rw [euclidNormSq3_smul, ← hρ_sq]
        field_simp [hρ_ne]
      · dsimp only [φ]
        rw [smul_smul, mul_inv_cancel₀ hρ_ne, one_smul]
  rw [← him]
  exact hP_conn.image φ hφ_cont.continuousOn

/-- The spatial exterior domain `S.Q = S.Ψ₃ '' exteriorBall3 1` is connected. -/
theorem isConnected_Q4 (S : RotatingDegenerateVacuumExterior4) :
    IsConnected S.Q := by
  rw [S.Q_eq_image]
  exact (isConnected_exteriorBall3 1 zero_le_one).image S.Ψ₃
    (S.continuousOn_Ψ₃.mono S.exteriorBall3_one_sub_r_in)

/-- The 4D exterior spacetime `S.exteriorDomain = stationaryCylinder4 S.Q` is connected. -/
theorem isConnected_exteriorDomain4 (S : RotatingDegenerateVacuumExterior4) :
    IsConnected S.exteriorDomain :=
  isConnected_stationaryCylinder4 (isConnected_Q4 S)

/-- For any open neighborhood `W_col'` of `S.horizonSection3 = S.Ψ₃ '' unitSphere3`, there exists
`R_init ∈ (1, 2)` such that the open inner spherical shell
`{u : Vec3 | 1 < euclidNormSq3 u ∧ euclidNormSq3 u < R_init²}` maps under `S.Ψ₃` into
`W_col' ∩ S.Q`. -/
theorem exists_inner_annulus_sub_collar4
    (S : RotatingDegenerateVacuumExterior4)
    {W_col' : Set Vec3} (hW_open : IsOpen W_col')
    (hH_sub : S.horizonSection3 ⊆ W_col') :
    ∃ R_init : ℝ, 1 < R_init ∧ R_init < 2 ∧
      ∀ u : Vec3, 1 < euclidNormSq3 u → euclidNormSq3 u < R_init ^ 2 →
        S.Ψ₃ u ∈ W_col' ∩ S.Q := by
  let U_pre : Set Vec3 := {u ∈ exteriorBall3 S.r_in | S.Ψ₃ u ∈ W_col'}
  have hU_pre_open : IsOpen U_pre :=
    S.continuousOn_Ψ₃.isOpen_inter_preimage (isOpen_exteriorBall3 S.r_in) hW_open
  have hsph_sub : unitSphere3 ⊆ U_pre := fun u hu =>
    ⟨S.unitSphere3_sub_exteriorBall3_r_in hu, hH_sub ⟨u, hu, rfl⟩⟩
  let K : Set Vec3 :=
    {u : Vec3 | (1 : ℝ) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (2 : ℝ) ^ 2} \ U_pre
  have hK_cpt : IsCompact K := (isCompact_closedShell3 1 2).diff hU_pre_open
  by_cases hK_ne : K.Nonempty
  · obtain ⟨u_min, hu_min, hmin⟩ :=
      hK_cpt.exists_isMinOn hK_ne continuous_euclidNormSq3.continuousOn
    have hu_gt1 : 1 < euclidNormSq3 u_min := by
      refine lt_of_le_of_ne (by simpa using hu_min.1.1) fun heq => ?_
      exact hu_min.2 (hsph_sub heq.symm)
    let R_init : ℝ := min (3 / 2 : ℝ) (Real.sqrt (euclidNormSq3 u_min))
    have hsqrt_gt1 : 1 < Real.sqrt (euclidNormSq3 u_min) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hu_gt1
    have hR_gt1 : 1 < R_init := lt_min (by norm_num) hsqrt_gt1
    have hR_lt2 : R_init < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨R_init, hR_gt1, hR_lt2, ?_⟩
    intro u hu1 hu_lt
    have hu_ext1 : u ∈ exteriorBall3 1 := by simpa [exteriorBall3] using hu1
    have hu_Q : S.Ψ₃ u ∈ S.Q := by rw [S.Q_eq_image]; exact ⟨u, hu_ext1, rfl⟩
    refine ⟨?_, hu_Q⟩
    by_contra hnotW
    have hu_K : u ∈ K := by
      refine ⟨⟨by linarith, ?_⟩, fun hU => hnotW hU.2⟩
      have : R_init ^ 2 < (2 : ℝ) ^ 2 := by nlinarith [hR_gt1, hR_lt2]
      linarith
    have hge : euclidNormSq3 u_min ≤ euclidNormSq3 u := hmin hu_K
    have hR_le_sq : R_init ^ 2 ≤ euclidNormSq3 u_min := by
      have hle : R_init ≤ Real.sqrt (euclidNormSq3 u_min) := min_le_right _ _
      have hsq : R_init ^ 2 ≤ (Real.sqrt (euclidNormSq3 u_min)) ^ 2 := by
        nlinarith [hR_gt1, hle]
      rwa [Real.sq_sqrt (euclidNormSq3_nonneg u_min)] at hsq
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨3 / 2, by norm_num, by norm_num, ?_⟩
    intro u hu1 hu_lt
    have hu_ext1 : u ∈ exteriorBall3 1 := by simpa [exteriorBall3] using hu1
    have hu_Q : S.Ψ₃ u ∈ S.Q := by rw [S.Q_eq_image]; exact ⟨u, hu_ext1, rfl⟩
    refine ⟨?_, hu_Q⟩
    by_contra hnotW
    have hu_K : u ∈ K := ⟨⟨by linarith, by linarith⟩, fun hU => hnotW hU.2⟩
    rw [hK_ne] at hu_K
    exact hu_K

/-! ### 4. Unipotent null-rotation exclusion of ergosurface fixed points (`{Z = 0} ∩ E₀ = ∅`) -/

/-- Given a Lorentzian inner product matrix `M`, a nonzero null vector `T₀` (`M(T₀, T₀) = 0`), and a
unit spacelike vector `e₁` (`M(e₁, e₁) = 1`) orthogonal to `T₀` (`M(T₀, e₁) = 0`), there exist a
complementary null vector `K₀` and unit spacelike vector `e₂` forming an adapted null-orthonormal
basis `(T₀, K₀, e₁, e₂)` with explicit inner-product expansion formula for every `v : Vec4`. -/
private lemma exists_adapted_null_tetrad_with_spacelike4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {T₀ e₁ : Vec4} (hT_ne : T₀ ≠ 0) (hT_null : quadForm4 M T₀ = 0)
    (he₁_unit : quadForm4 M e₁ = 1) (hTe₁ : bilinForm4 M T₀ e₁ = 0) :
    ∃ K₀ e₂ : Vec4,
      quadForm4 M K₀ = 0 ∧
      bilinForm4 M T₀ K₀ = -1 ∧
      bilinForm4 M e₁ K₀ = 0 ∧
      quadForm4 M e₂ = 1 ∧
      bilinForm4 M T₀ e₂ = 0 ∧
      bilinForm4 M e₁ e₂ = 0 ∧
      bilinForm4 M K₀ e₂ = 0 ∧
      ∀ v : Vec4,
        v = (-bilinForm4 M K₀ v) • T₀ +
            (-bilinForm4 M T₀ v) • K₀ +
            (bilinForm4 M e₁ v) • e₁ +
            (bilinForm4 M e₂ v) • e₂ := by
  obtain ⟨B, hB0, hBMB, hBdet_sq, hMinv⟩ := exists_null_tetrad_of_null_vec4 hM hT_ne hT_null
  let b : Fin 4 → Vec4 := fun j μ => B μ j
  have hb0 : b 0 = T₀ := funext hB0
  have hbilin_b : ∀ i j : Fin 4, bilinForm4 M (b i) (b j) = nullTetradGram4 i j := by
    intro i j
    have hentry := congr_fun (congr_fun hBMB i) j
    rw [← hentry]
    unfold bilinForm4
    simp only [b, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hM_det_ne : M.det ≠ 0 := ne_of_lt hM.det_neg
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  -- Basis expansion in `(b 0, b 1, b 2, b 3)` using `M⁻¹ = B * nullTetradGram4 * Bᵀ`.
  have hexpand_b : ∀ v : Vec4,
      v = (-bilinForm4 M (b 1) v) • b 0 +
          (-bilinForm4 M (b 0) v) • b 1 +
          (bilinForm4 M (b 2) v) • b 2 +
          (bilinForm4 M (b 3) v) • b 3 := by
    intro v
    have hMv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
    ext μ
    have hμ := congr_fun hMv μ
    rw [← hμ, hMinv]
    change (∑ α : Fin 4, (B * nullTetradGram4 * B.transpose) μ α * (∑ β : Fin 4, M α β * v β)) = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    norm_num [nullTetradGram4]
    unfold bilinForm4
    simp only [b, Fin.sum_univ_four]
    ring
  -- Expand `e₁`: since `M(b 0, e₁) = M(T₀, e₁) = 0`, its `b 1` coefficient vanishes.
  let c₀ : ℝ := -bilinForm4 M (b 1) e₁
  let x₂ : ℝ := bilinForm4 M (b 2) e₁
  let x₃ : ℝ := bilinForm4 M (b 3) e₁
  have hb0_e1 : bilinForm4 M (b 0) e₁ = 0 := by rwa [hb0]
  have he1_eq : e₁ = c₀ • b 0 + x₂ • b 2 + x₃ • b 3 := by
    have h := hexpand_b e₁
    rw [hb0_e1, neg_zero, zero_smul, add_zero] at h
    exact h
  -- Bilinear combinations on linear combinations of `b i`.
  have hbilin_e1_e1 : quadForm4 M e₁ = x₂ ^ 2 + x₃ ^ 2 := by
    change bilinForm4 M e₁ e₁ = _
    rw [he1_eq]
    simp only [bilinForm4_add_left, bilinForm4_add_right,
      bilinForm4_smul_left, bilinForm4_smul_right, hbilin_b]
    norm_num [nullTetradGram4]
    ring
  have hx_unit : x₂ ^ 2 + x₃ ^ 2 = 1 := by linarith [he₁_unit, hbilin_e1_e1]
  let e₂ : Vec4 := (-x₃) • b 2 + x₂ • b 3
  let K₀ : Vec4 := b 1 + c₀ • e₁ - (c₀ ^ 2 / 2) • T₀
  have hTe₂ : bilinForm4 M T₀ e₂ = 0 := by
    rw [← hb0]; dsimp only [e₂]
    simp only [bilinForm4_add_right, bilinForm4_smul_right, hbilin_b]
    norm_num [nullTetradGram4]
  have he₁e₂ : bilinForm4 M e₁ e₂ = 0 := by
    rw [he1_eq]; dsimp only [e₂]
    simp only [bilinForm4_add_left, bilinForm4_add_right,
      bilinForm4_smul_left, bilinForm4_smul_right, hbilin_b]
    norm_num [nullTetradGram4]
    ring
  have he₂_unit : quadForm4 M e₂ = 1 := by
    change bilinForm4 M e₂ e₂ = 1
    dsimp only [e₂]
    simp only [bilinForm4_add_left, bilinForm4_add_right,
      bilinForm4_smul_left, bilinForm4_smul_right, hbilin_b]
    norm_num [nullTetradGram4]
    linarith [hx_unit]
  have hb1_e1 : bilinForm4 M (b 1) e₁ = -c₀ := by dsimp only [c₀]; ring
  have hb1_e2 : bilinForm4 M (b 1) e₂ = 0 := by
    dsimp only [e₂]
    simp only [bilinForm4_add_right, bilinForm4_smul_right, hbilin_b]
    norm_num [nullTetradGram4]
  have hTK₀ : bilinForm4 M T₀ K₀ = -1 := by
    dsimp only [K₀]
    rw [bilinForm4_sub_right, bilinForm4_add_right,
        bilinForm4_smul_right, bilinForm4_smul_right,
        ← hb0, hbilin_b 0 1, hb0, hTe₁, show bilinForm4 M T₀ T₀ = 0 from hT_null]
    norm_num [nullTetradGram4]
  have he₁K₀ : bilinForm4 M e₁ K₀ = 0 := by
    dsimp only [K₀]
    rw [bilinForm4_sub_right, bilinForm4_add_right,
        bilinForm4_smul_right, bilinForm4_smul_right,
        bilinForm4_symm hM.symm e₁ (b 1), hb1_e1,
        show bilinForm4 M e₁ e₁ = 1 from he₁_unit,
        bilinForm4_symm hM.symm e₁ T₀, hTe₁]
    ring
  have hK₀e₂ : bilinForm4 M K₀ e₂ = 0 := by
    dsimp only [K₀]
    rw [bilinForm4_sub_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left,
        hb1_e2, he₁e₂, hTe₂]
    ring
  have hK₀_null : quadForm4 M K₀ = 0 := by
    change bilinForm4 M K₀ K₀ = 0
    dsimp only [K₀]
    simp only [bilinForm4_sub_left, bilinForm4_sub_right,
      bilinForm4_add_left, bilinForm4_add_right,
      bilinForm4_smul_left, bilinForm4_smul_right]
    rw [hbilin_b 1 1, hb1_e1, bilinForm4_symm hM.symm e₁ (b 1), hb1_e1,
        ← hb0, hbilin_b 1 0, hbilin_b 0 1, hb0,
        show bilinForm4 M e₁ e₁ = 1 from he₁_unit,
        bilinForm4_symm hM.symm e₁ T₀, hTe₁,
        show bilinForm4 M T₀ T₀ = 0 from hT_null]
    norm_num [nullTetradGram4]
    ring
  refine ⟨K₀, e₂, hK₀_null, hTK₀, he₁K₀, he₂_unit, hTe₂, he₁e₂, hK₀e₂, ?_⟩
  intro v
  let w : Vec4 :=
    (-bilinForm4 M K₀ v) • T₀ +
    (-bilinForm4 M T₀ v) • K₀ +
    (bilinForm4 M e₁ v) • e₁ +
    (bilinForm4 M e₂ v) • e₂
  -- Show `v - w = 0` by checking `M(v - w, ·)` against `(T₀, K₀, e₁, e₂)` and expanding `b i` in `(T₀, K₀, e₁, e₂)`.
  have hTw : bilinForm4 M T₀ w = bilinForm4 M T₀ v := by
    dsimp only [w]
    simp only [bilinForm4_add_right, bilinForm4_smul_right,
      show bilinForm4 M T₀ T₀ = 0 from hT_null, hTK₀, hTe₁, hTe₂]
    ring
  have hKw : bilinForm4 M K₀ w = bilinForm4 M K₀ v := by
    dsimp only [w]
    simp only [bilinForm4_add_right, bilinForm4_smul_right,
      bilinForm4_symm hM.symm K₀ T₀, hTK₀,
      show bilinForm4 M K₀ K₀ = 0 from hK₀_null,
      bilinForm4_symm hM.symm K₀ e₁, he₁K₀, hK₀e₂]
    ring
  have he1w : bilinForm4 M e₁ w = bilinForm4 M e₁ v := by
    dsimp only [w]
    simp only [bilinForm4_add_right, bilinForm4_smul_right,
      bilinForm4_symm hM.symm e₁ T₀, hTe₁, he₁K₀,
      show bilinForm4 M e₁ e₁ = 1 from he₁_unit, he₁e₂]
    ring
  have he2w : bilinForm4 M e₂ w = bilinForm4 M e₂ v := by
    dsimp only [w]
    simp only [bilinForm4_add_right, bilinForm4_smul_right,
      bilinForm4_symm hM.symm e₂ T₀, hTe₂,
      bilinForm4_symm hM.symm e₂ K₀, hK₀e₂,
      bilinForm4_symm hM.symm e₂ e₁, he₁e₂,
      show bilinForm4 M e₂ e₂ = 1 from he₂_unit]
    ring
  -- Express `b 2` and `b 3` as linear combinations of `T₀, e₁, e₂`, and `b 1` in `T₀, e₁, K₀`.
  have hb2_eq : b 2 = x₂ • e₁ - x₃ • e₂ - (x₂ * c₀) • T₀ := by
    rw [he1_eq, hb0]; dsimp only [e₂]
    ext μ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b 2 μ) * hx_unit
  have hb3_eq : b 3 = x₃ • e₁ + x₂ • e₂ - (x₃ * c₀) • T₀ := by
    rw [he1_eq, hb0]; dsimp only [e₂]
    ext μ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b 3 μ) * hx_unit
  have hb1_eq : b 1 = K₀ - c₀ • e₁ + (c₀ ^ 2 / 2) • T₀ := by
    dsimp only [K₀]; ext μ; simp; ring
  have hd_zero : v - w = 0 := by
    rw [hexpand_b (v - w)]
    have h0 : bilinForm4 M (b 0) (v - w) = 0 := by
      rw [hb0, bilinForm4_sub_right, hTw, sub_self]
    have hT_vw : bilinForm4 M T₀ (v - w) = 0 := by rwa [← hb0]
    have hK_vw : bilinForm4 M K₀ (v - w) = 0 := by
      rw [bilinForm4_sub_right, hKw, sub_self]
    have he1_vw : bilinForm4 M e₁ (v - w) = 0 := by
      rw [bilinForm4_sub_right, he1w, sub_self]
    have he2_vw : bilinForm4 M e₂ (v - w) = 0 := by
      rw [bilinForm4_sub_right, he2w, sub_self]
    have h1 : bilinForm4 M (b 1) (v - w) = 0 := by
      rw [hb1_eq]
      simp only [bilinForm4_add_left, bilinForm4_sub_left, bilinForm4_smul_left, hK_vw, he1_vw, hT_vw]
      ring
    have h2 : bilinForm4 M (b 2) (v - w) = 0 := by
      rw [hb2_eq]
      simp only [bilinForm4_sub_left, bilinForm4_smul_left, he1_vw, he2_vw, hT_vw]
      ring
    have h3 : bilinForm4 M (b 3) (v - w) = 0 := by
      rw [hb3_eq]
      simp only [bilinForm4_add_left, bilinForm4_sub_left, bilinForm4_smul_left,
        he1_vw, he2_vw, hT_vw]
      ring
    simp [h0, h1, h2, h3]
  exact sub_eq_zero.mp hd_zero

/-- **Ergosurface Fixed-Point Exclusion under `NT`**:
for any `S : RotatingDegenerateVacuumExterior4`, any open connected `W ⊆ S.Q`, and any effective
`2π`-periodic Killing flow `(Z, Φ)` on `stationaryCylinder4 W` commuting with `T = stationaryVec4`,
`Z` never vanishes at any point `x ∈ stationaryCylinder4 W ∩ S.ergosurface`. -/
theorem ergosurface_killing_ne_zero4
    (S : RotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub : W ⊆ S.Q)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W))
    {x : Vec4} (hxW : x ∈ stationaryCylinder4 W) (hx_ergo : x ∈ S.ergosurface) :
    Z x ≠ 0 := by
  intro hZx
  let U : Set Vec4 := stationaryCylinder4 W
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hW_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4 hW_conn
  have hU_sub_Ω : U ⊆ stationaryCylinder4 S.Ω₃ := fun _ hy => S.Q_sub_Ω₃ (hW_sub hy)
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hgU : IsSmoothLorentzianMetric4 S.g U :=
    ⟨hU_open, fun a b => (hgΩ.smooth a b).mono hU_sub_Ω, fun y hy => hgΩ.lorentzian y (hU_sub_Ω hy)⟩
  have hpflow := hflow.toIsPeriodicKillingFlow4
  obtain ⟨hpush_Z, hpush_T, hZ_ne_orb, _⟩ :=
    hpflow.pushforward_and_norm_const hgΩ hU_open hU_sub_Ω
  -- 1. `Z (Φ s x) = 0` for all `s`, hence `Φ θ x = x` for all `θ ∈ ℝ`.
  have hZ_orb_zero : ∀ s : ℝ, Z (Φ s x) = 0 := by
    intro s
    by_contra hne
    have hy : Φ s x ∈ U := hflow.flow_maps s x hxW
    have hback := hZ_ne_orb (-s) (Φ s x) hy hne
    have hinv : Φ (-s) (Φ s x) = x := by
      rw [← hflow.flow_add (-s) s x hxW, neg_add_cancel, hflow.flow_zero x hxW]
    rw [hinv] at hback
    exact hback hZx
  have hfix : ∀ θ : ℝ, Φ θ x = x := by
    intro θ
    ext μ
    have hd0 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Φ t x μ) 0 s := by
      intro s
      have hd := hpflow.hasDerivAt_flow hU_open hxW s μ
      rwa [hZ_orb_zero s, Pi.zero_apply] at hd
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd0 s).differentiableAt)
      (fun s => (hd0 s).deriv) θ 0
    rwa [hflow.flow_zero x hxW] at hconst
  -- 2. Smoothness and 1-parameter group properties of `L θ := fderiv ℝ (Φ θ) x`.
  have hopen_prod : IsOpen (Set.univ ×ˢ U : Set (ℝ × Vec4)) := isOpen_univ.prod hU_open
  have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
      (Set.univ ×ˢ U) := contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΦ_cd_on : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ θ) U := fun θ =>
    hΦ_joint_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨trivial, hy⟩
  have hΦ_diff_at : ∀ (θ : ℝ) {y : Vec4}, y ∈ U → DifferentiableAt ℝ (Φ θ) y := fun θ {y} hy =>
    (((hΦ_cd_on θ).contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  let L : ℝ → Vec4 →L[ℝ] Vec4 := fun θ => fderiv ℝ (Φ θ) x
  have hL_zero : L 0 = ContinuousLinearMap.id ℝ Vec4 := by
    have hev : Φ 0 =ᶠ[nhds x] (fun y : Vec4 => y) := by
      filter_upwards [hU_open.mem_nhds hxW] with y hy
      exact hflow.flow_zero y hy
    dsimp only [L]
    rw [hev.fderiv_eq, fderiv_fun_id]
  have hL_2pi : L (2 * Real.pi) = ContinuousLinearMap.id ℝ Vec4 := by
    have hev : Φ (2 * Real.pi) =ᶠ[nhds x] (fun y : Vec4 => y) := by
      filter_upwards [hU_open.mem_nhds hxW] with y hy
      exact hflow.flow_period y hy
    dsimp only [L]
    rw [hev.fderiv_eq, fderiv_fun_id]
  have hL_add : ∀ θ₁ θ₂ : ℝ, L (θ₁ + θ₂) = (L θ₁).comp (L θ₂) := by
    intro θ₁ θ₂
    have hev : Φ (θ₁ + θ₂) =ᶠ[nhds x] (Φ θ₁) ∘ (Φ θ₂) := by
      filter_upwards [hU_open.mem_nhds hxW] with y hy
      exact hflow.flow_add θ₁ θ₂ y hy
    have hd1 : HasFDerivAt (Φ θ₁) (L θ₁) (Φ θ₂ x) := by
      rw [hfix θ₂]; exact (hΦ_diff_at θ₁ hxW).hasFDerivAt
    have hd2 : HasFDerivAt (Φ θ₂) (L θ₂) x := (hΦ_diff_at θ₂ hxW).hasFDerivAt
    dsimp only [L]
    rw [hev.fderiv_eq, (hd1.comp x hd2).fderiv]
  have hL_cont : ∀ v : Vec4, Continuous (fun θ : ℝ => L θ v) := by
    intro v
    have hfd_cd : ContDiffOn ℝ (0 : ℕ∞)
        (fun p : ℝ × Vec4 => fderiv ℝ (fun q : ℝ × Vec4 => Φ q.1 q.2) p (0, v))
        (Set.univ ×ˢ U) := by
      have hf := hΦ_joint_cd.fderiv_of_isOpen (m := (0 : ℕ∞)) hopen_prod (by simp)
      exact hf.clm_apply contDiffOn_const
    have hcomp_cont : Continuous
        (fun θ : ℝ => fderiv ℝ (fun q : ℝ × Vec4 => Φ q.1 q.2) (θ, x) (0, v)) :=
      hfd_cd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun θ => ⟨trivial, hxW⟩
    have heq : (fun θ : ℝ => L θ v) =
        fun θ : ℝ => fderiv ℝ (fun q : ℝ × Vec4 => Φ q.1 q.2) (θ, x) (0, v) := by
      ext θ μ
      have hjd : DifferentiableAt ℝ (fun q : ℝ × Vec4 => Φ q.1 q.2) (θ, x) :=
        (((hΦ_joint_cd.contDiffAt (hopen_prod.mem_nhds ⟨trivial, hxW⟩)).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hin : HasFDerivAt (fun y : Vec4 => (θ, y))
          (ContinuousLinearMap.inr ℝ ℝ Vec4) x :=
        (hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x)
      have hc := hjd.hasFDerivAt.comp x hin
      change HasFDerivAt (Φ θ) _ x at hc
      have hf := congr_arg (fun T : Vec4 →L[ℝ] Vec4 => T v μ) hc.fderiv
      simpa [L] using hf
    rwa [heq]
  -- 3. `L θ` is a `S.g x`-isometry fixing `T₀ = stationaryVec4 x` and `G = ∇(g(T, T))(x)`.
  let M : Matrix (Fin 4) (Fin 4) ℝ := S.g x
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := hU_sub_Ω hxW
  have hM : IsLorentzianMatrix4 M := S.vacuum.lorentzian x hxΩ
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hL_iso : ∀ (θ : ℝ) (u v : Vec4),
      bilinForm4 M (L θ u) (L θ v) = bilinForm4 M u v := by
    intro θ u v
    have hiso := hpflow.isometry hgΩ hU_open hU_sub_Ω θ hxW u v
    rwa [hfix θ] at hiso
  let T₀ : Vec4 := stationaryVec4 x
  have hT_ne : T₀ ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num [T₀, stationaryVec4, basisVec4] at this
  have hT_null : quadForm4 M T₀ = 0 := hx_ergo.2
  have hL_T₀ : ∀ θ : ℝ, L θ T₀ = T₀ := by
    intro θ
    have hp := hpush_T θ x hxW
    dsimp only [L, T₀]
    rwa [hfix θ] at hp
  let f_T : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hfT_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_T (stationaryCylinder4 S.Ω₃) := by
    unfold f_T killingNorm4 quadForm4 bilinForm4
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (contDiffOn_const.mul (S.vacuum.smooth a b)).mul contDiffOn_const
  have hfT_d : DifferentiableAt ℝ f_T x :=
    (((hfT_cd.contDiffAt ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hxΩ)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hfT_inv : ∀ θ : ℝ, ∀ y ∈ U, f_T (Φ θ y) = f_T y := by
    intro θ y hy
    have hiso := hpflow.isometry hgΩ hU_open hU_sub_Ω θ hy (stationaryVec4 y) (stationaryVec4 y)
    rw [hpush_T θ y hy] at hiso
    exact hiso
  let df : Vec4 := fun μ => pderiv4 μ f_T x
  let G : Vec4 := raiseCovec4 M df
  have hG_bilin : ∀ v : Vec4, bilinForm4 M G v = dirDeriv4 f_T x v := by
    intro v
    rw [bilinForm4_raiseCovec4_left hM.symm hM_unit]
    unfold dirDeriv4 df
    refine Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hL_G : ∀ θ : ℝ, L θ G = G := by
    intro θ
    have hdir_inv : ∀ v : Vec4, dirDeriv4 f_T x (L (-θ) v) = dirDeriv4 f_T x v := by
      intro v
      have hev : (f_T ∘ Φ (-θ)) =ᶠ[nhds x] f_T := by
        filter_upwards [hU_open.mem_nhds hxW] with y hy
        exact hfT_inv (-θ) y hy
      have hd_comp : HasFDerivAt (f_T ∘ Φ (-θ))
          ((fderiv ℝ f_T x).comp (L (-θ))) x := by
        have h1 : HasFDerivAt f_T (fderiv ℝ f_T x) (Φ (-θ) x) := by
          rw [hfix (-θ)]; exact hfT_d.hasFDerivAt
        exact h1.comp x (hΦ_diff_at (-θ) hxW).hasFDerivAt
      have heq_clm := (hd_comp.congr_of_eventuallyEq hev.symm).fderiv
      have happ := congr_arg (fun T : Vec4 →L[ℝ] ℝ => T v) heq_clm
      dsimp only [ContinuousLinearMap.comp_apply] at happ
      rw [fderiv_apply_eq_sum_pderiv4 f_T x (L (-θ) v),
          fderiv_apply_eq_sum_pderiv4 f_T x v] at happ
      exact happ.symm
    have hM_eq : M *ᵥ (L θ G - G) = 0 := by
      ext μ
      rw [Pi.zero_apply]
      have hbv : bilinForm4 M (L θ G - G) (basisVec4 μ) = 0 := by
        rw [bilinForm4_sub_left]
        have hinv_v : L θ (L (-θ) (basisVec4 μ)) = basisVec4 μ := by
          have hc := hL_add θ (-θ)
          rw [add_neg_cancel, hL_zero] at hc
          exact congr_arg (fun T : Vec4 →L[ℝ] Vec4 => T (basisVec4 μ)) hc.symm
        have hiso_G : bilinForm4 M (L θ G) (basisVec4 μ) = bilinForm4 M G (L (-θ) (basisVec4 μ)) := by
          have h := hL_iso θ G (L (-θ) (basisVec4 μ))
          rwa [hinv_v] at h
        rw [hiso_G, hG_bilin, hG_bilin, hdir_inv, sub_self]
      have hbv_eq : bilinForm4 M (L θ G - G) (basisVec4 μ) = (M *ᵥ (L θ G - G)) μ := by
        unfold bilinForm4 Matrix.mulVec dotProduct
        have hsym : ∀ ν : Fin 4, M ν μ = M μ ν := fun ν => by
          have := congr_fun (congr_fun hM.symm μ) ν
          simpa [Matrix.transpose_apply] using this
        simp only [basisVec4_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun ν _ => by rw [hsym ν]; ring
      rwa [← hbv_eq]
    have hzero : L θ G - G = 0 := by
      have := congr_arg (M⁻¹ *ᵥ ·) hM_eq
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec] at this
    exact sub_eq_zero.mp hzero
  -- 4. Normalize `e₁ = G / √(M(G, G))` (`M(G, G) > 0` by `ergosurface_grad_norm_pos`) and build `(T₀, K₀, e₁, e₂)`.
  have hG_pos : 0 < quadForm4 M G := by
    rw [quadForm4_raiseCovec4 hM.symm hM_unit df]
    exact S.ergosurface_grad_norm_pos hx_ergo
  have hTG : bilinForm4 M T₀ G = 0 := by
    rw [bilinForm4_symm hM.symm, hG_bilin]
    have h0 : pderiv4 0 f_T x = 0 := S.pderiv4_zero_killingNorm_stationary hxΩ
    unfold dirDeriv4 T₀ stationaryVec4
    simp [basisVec4_apply, h0]
  let sG : ℝ := Real.sqrt (quadForm4 M G)
  have hsG_pos : 0 < sG := Real.sqrt_pos.mpr hG_pos
  have hsG_ne : sG ≠ 0 := ne_of_gt hsG_pos
  let e₁ : Vec4 := sG⁻¹ • G
  have he₁_unit : quadForm4 M e₁ = 1 := by
    dsimp only [e₁]
    rw [quadForm4_smul, inv_pow, Real.sq_sqrt (le_of_lt hG_pos), inv_mul_cancel₀ (ne_of_gt hG_pos)]
  have hTe₁ : bilinForm4 M T₀ e₁ = 0 := by
    dsimp only [e₁]; rw [bilinForm4_smul_right, hTG, mul_zero]
  have hL_e₁ : ∀ θ : ℝ, L θ e₁ = e₁ := fun θ => by
    dsimp only [e₁]; rw [map_smul, hL_G θ]
  obtain ⟨K₀, e₂, hK₀_null, hTK₀, he₁K₀, he₂_unit, hTe₂, he₁e₂, hK₀e₂, hexpand⟩ :=
    exists_adapted_null_tetrad_with_spacelike4 hM hT_ne hT_null he₁_unit hTe₁
  -- 5. Parabolic null-rotation action on `e₂`: `L θ e₂ = α(θ) • T₀ + e₂`, `α(θ₁ + θ₂) = α(θ₁) + α(θ₂)`, `α(2π) = 0`.
  let α : ℝ → ℝ := fun θ => -bilinForm4 M K₀ (L θ e₂)
  let β : ℝ → ℝ := fun θ => bilinForm4 M e₂ (L θ e₂)
  have hLe₂_decomp : ∀ θ : ℝ, L θ e₂ = α θ • T₀ + β θ • e₂ := by
    intro θ
    have h1 : bilinForm4 M T₀ (L θ e₂) = 0 := by
      rw [← hL_T₀ θ, hL_iso θ T₀ e₂, hTe₂]
    have h2 : bilinForm4 M e₁ (L θ e₂) = 0 := by
      rw [← hL_e₁ θ, hL_iso θ e₁ e₂, he₁e₂]
    have hex := hexpand (L θ e₂)
    rw [h1, h2, neg_zero, zero_smul, zero_smul, add_zero, add_zero] at hex
    exact hex
  have hβ_sq : ∀ θ : ℝ, β θ ^ 2 = 1 := by
    intro θ
    have hq : quadForm4 M (L θ e₂) = 1 := by
      change bilinForm4 M (L θ e₂) (L θ e₂) = 1
      rw [hL_iso θ e₂ e₂]; exact he₂_unit
    have hcalc : quadForm4 M (L θ e₂) = β θ ^ 2 := by
      rw [hLe₂_decomp θ]
      change bilinForm4 M (α θ • T₀ + β θ • e₂) (α θ • T₀ + β θ • e₂) = _
      simp only [bilinForm4_add_left, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        show bilinForm4 M T₀ T₀ = 0 from hT_null, hTe₂,
        bilinForm4_symm hM.symm e₂ T₀,
        show bilinForm4 M e₂ e₂ = 1 from he₂_unit]
      ring
    linarith
  have hβ_cont : Continuous β := by
    dsimp only [β]; unfold bilinForm4
    exact continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      (continuous_const.mul continuous_const).mul ((continuous_apply ν).comp (hL_cont e₂))
  have hβ_zero : β 0 = 1 := by
    dsimp only [β]; rw [hL_zero, ContinuousLinearMap.id_apply]; exact he₂_unit
  have hβ_one : ∀ θ : ℝ, β θ = 1 := by
    intro θ
    have hdic : β θ = 1 ∨ β θ = -1 := sq_eq_one_iff.mp (hβ_sq θ)
    rcases hdic with h1 | hm1
    · exact h1
    · exfalso
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (β θ) (β 0) := by
        rw [hm1, hβ_zero, Set.uIcc_of_le (by norm_num)]
        exact ⟨by norm_num, by norm_num⟩
      have hivt : (0 : ℝ) ∈ β '' Set.uIcc θ 0 :=
        intermediate_value_uIcc hβ_cont.continuousOn h0_mem
      rcases hivt with ⟨θ₀, -, hβ0⟩
      have hsq0 := hβ_sq θ₀
      rw [hβ0] at hsq0
      norm_num at hsq0
  have hLe₂ : ∀ θ : ℝ, L θ e₂ = α θ • T₀ + e₂ := fun θ => by
    rw [hLe₂_decomp θ, hβ_one θ, one_smul]
  have hα_2pi : α (2 * Real.pi) = 0 := by
    dsimp only [α]
    rw [hL_2pi, ContinuousLinearMap.id_apply, hK₀e₂, neg_zero]
  have hα_add : ∀ θ₁ θ₂ : ℝ, α (θ₁ + θ₂) = α θ₁ + α θ₂ := by
    intro θ₁ θ₂
    have hcomp_e2 : L (θ₁ + θ₂) e₂ = (α θ₂ + α θ₁) • T₀ + e₂ := by
      rw [hL_add θ₁ θ₂, ContinuousLinearMap.comp_apply, hLe₂ θ₂,
          map_add, map_smul, hL_T₀ θ₁, hLe₂ θ₁]
      ext μ; simp; ring
    have h1 := hLe₂ (θ₁ + θ₂)
    have h0 := congr_fun (h1.symm.trans hcomp_e2) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T₀, stationaryVec4,
      basisVec4_apply, ↓reduceIte, mul_one] at h0
    linarith
  have hα_pi : α Real.pi = 0 := by
    have h2 : α (Real.pi + Real.pi) = α Real.pi + α Real.pi := hα_add Real.pi Real.pi
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, hα_2pi] at h2
    linarith
  have hL_pi_e₂ : L Real.pi e₂ = e₂ := by
    rw [hLe₂ Real.pi, hα_pi, zero_smul, zero_add]
  -- 6. Deduce `L Real.pi K₀ = K₀`, hence `L Real.pi = id` and `jacobianMat4 (Φ Real.pi) x = 1`.
  have hL_pi_K₀ : L Real.pi K₀ = K₀ := by
    have h1 : bilinForm4 M T₀ (L Real.pi K₀) = -1 := by
      rw [← hL_T₀ Real.pi, hL_iso Real.pi T₀ K₀, hTK₀]
    have h2 : bilinForm4 M e₁ (L Real.pi K₀) = 0 := by
      rw [← hL_e₁ Real.pi, hL_iso Real.pi e₁ K₀, he₁K₀]
    have h3 : bilinForm4 M e₂ (L Real.pi K₀) = 0 := by
      rw [← hL_pi_e₂, hL_iso Real.pi e₂ K₀,
          bilinForm4_symm hM.symm e₂ K₀, hK₀e₂]
    let γ_pi : ℝ := -bilinForm4 M K₀ (L Real.pi K₀)
    have hex := hexpand (L Real.pi K₀)
    rw [h1, h2, h3, neg_neg, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hex
    change L Real.pi K₀ = γ_pi • T₀ + K₀ at hex
    have hq0 : quadForm4 M (L Real.pi K₀) = 0 := by
      change bilinForm4 M (L Real.pi K₀) (L Real.pi K₀) = 0
      rw [hL_iso Real.pi K₀ K₀]; exact hK₀_null
    rw [hex] at hq0
    change bilinForm4 M (γ_pi • T₀ + K₀) (γ_pi • T₀ + K₀) = 0 at hq0
    simp only [bilinForm4_add_left, bilinForm4_add_right,
      bilinForm4_smul_left, bilinForm4_smul_right,
      show bilinForm4 M T₀ T₀ = 0 from hT_null, hTK₀,
      bilinForm4_symm hM.symm K₀ T₀,
      show bilinForm4 M K₀ K₀ = 0 from hK₀_null] at hq0
    have hγ0 : γ_pi = 0 := by linarith
    rw [hex, hγ0, zero_smul, zero_add]
  have hL_pi_id : ∀ v : Vec4, L Real.pi v = v := by
    intro v
    conv_lhs => rw [hexpand v]
    simp only [map_add, map_smul, hL_T₀ Real.pi, hL_pi_K₀, hL_e₁ Real.pi, hL_pi_e₂]
    exact (hexpand v).symm
  have hjac_pi : jacobianMat4 (Φ Real.pi) x = 1 := by
    ext m a
    rw [jacobianMat4_eq_fderiv_apply (hΦ_diff_at Real.pi hxW) m a]
    change (L Real.pi (basisVec4 a)) m = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
    rw [hL_pi_id (basisVec4 a), basisVec4_apply, Matrix.one_apply]
  -- 7. Connected Lorentzian isometry rigidity forces `Φ Real.pi = id` on `U`, contradicting `effective_period`.
  have hΦ_pi_iso : ∀ y ∈ U, pullbackSym2_4 (Φ Real.pi) S.g y = S.g y := by
    intro y hy
    ext a b
    rw [pullbackSym2_4_apply]
    have hiso := hpflow.isometry hgΩ hU_open hU_sub_Ω Real.pi hy (basisVec4 a) (basisVec4 b)
    have hbasis : bilinForm4 (S.g y) (basisVec4 a) (basisVec4 b) = S.g y a b := by
      unfold bilinForm4
      simp [basisVec4_apply]
    rw [← hbasis, ← hiso]
    unfold bilinForm4
    have hd := hΦ_diff_at Real.pi hy
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [jacobianMat4_eq_fderiv_apply hd m a, jacobianMat4_eq_fderiv_apply hd n b]
  have hall_fix := isometry_eq_id_on_connected_of_fix_and_jacobian_one4
    hgU hU_open hU_conn.isPreconnected Subset.rfl
    (fun m => ((coordCLM4 m).contDiff.comp_contDiffOn (hΦ_cd_on Real.pi)).of_le (by simp))
    (fun y hy => hflow.flow_maps Real.pi y hy)
    hΦ_pi_iso hxW (hfix Real.pi) hjac_pi
  obtain ⟨y_ne, hy_ne_U, hy_ne⟩ :=
    hflow.effective_period Real.pi Real.pi_pos (by linarith [Real.pi_pos])
  exact hy_ne (hall_fix y_ne hy_ne_U)

/-! ### 5. Assembly of `GlobalSmoothExteriorAxisymmetry4` and `{Z = 0} ⊆ {g(T, T) < 0}` -/

/-- Upgrades any global `2π`-periodic Killing flow `(Z, Φ)` on `S.toExterior.exteriorDomain`
agreeing with `S.toExterior.Z_col` on `stationaryCylinder4 P.C_plus` into a complete
`GlobalSmoothExteriorAxisymmetry4 S`. -/
def globalSmoothExteriorAxisymmetry_of_global_periodic_flow
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S.toExterior)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsEffectivePeriodicKillingFlow4 Z Φ S.toExterior.g S.toExterior.exteriorDomain)
    (hagrees : ∀ x ∈ stationaryCylinder4 P.C_plus, Z x = S.toExterior.Z_col x) :
    GlobalSmoothExteriorAxisymmetry4 S := by
  have hadm : IsAdmissibleErgoregionKillingExt4 S.toExterior P S.toExterior.Q Z Φ :=
    { W_open := S.toExterior.isOpen_Q
      W_connected := isConnected_Q4 S.toExterior
      W_sub_Q := Subset.rfl
      C_plus_sub_W := P.C_plus_sub_Q
      periodic_flow := hflow
      agrees_on_C_plus := hagrees }
  obtain ⟨hcirc, _, hspacelike⟩ :=
    admissible_ext_circularity_and_spacelike S.toExterior P hadm
  obtain ⟨horbit_pos, _⟩ :=
    admissible_ext_orbitArea_pos_and_axis_exclusion S.toExterior P hadm
  refine
    { W_col' := P.W_col'
      Z := Z
      Φ := Φ
      W_col'_open := P.W_col'_open
      W_col'_sub := P.W_col'_sub
      horizon_sub_W_col' := P.horizon_sub_W_col'
      periodic_flow := hflow
      agrees_on_collar := by
        intro x hx
        rw [P.collar_ext_eq] at hx
        exact hagrees x hx
      circularity := hcirc
      axis_nonempty := by
        obtain ⟨x_ax, hx_C, hZ_col_0⟩ := P.axis_in_C_plus
        exact ⟨x_ax, P.C_plus_sub_Q hx_C, (hagrees x_ax hx_C).trans hZ_col_0⟩
      spacelike_and_orbit_area_pos_off_axis := ?_ }
  intro x hx
  have hzero_norm : Z x = 0 → killingNorm4 Z S.toExterior.g x = 0 := fun h0 => by
    unfold killingNorm4 quadForm4 bilinForm4; simp [h0]
  have hzero_orb : Z x = 0 → orbitAreaInvariant4 stationaryVec4 Z S.toExterior.g x = 0 :=
    fun h0 => by unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [h0]
  refine ⟨⟨hzero_norm, fun hkn0 => ?_⟩, ⟨hzero_orb, fun horb0 => ?_⟩,
    fun hne => ⟨hspacelike x hx hne, horbit_pos x hx hne⟩⟩
  · by_contra hne
    linarith [hspacelike x hx hne]
  · by_contra hne
    linarith [horbit_pos x hx hne]

/-- **Global Axis Exclusion from the Closed Ergoregion (`{Z = 0} ⊆ {g(T, T) < 0}`)**:
for any `A : GlobalSmoothExteriorAxisymmetry4 S`, every symmetry-axis point `x ∈ E` (`A.Z x = 0`)
lies strictly inside the outer timelike region `killingNorm4 stationaryVec4 S.toExterior.g x < 0`. -/
theorem GlobalSmoothExteriorAxisymmetry4.axis_subset_timelike_region
    {S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4}
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) (hZx : A.Z x = 0) :
    killingNorm4 stationaryVec4 S.toExterior.g x < 0 := by
  by_contra hnot_neg
  have hge0 : 0 ≤ killingNorm4 stationaryVec4 S.toExterior.g x := not_lt.mp hnot_neg
  rcases lt_or_eq_of_le hge0 with hpos | heq0
  · -- Case `0 < g_x(T, T)`: show `J := fderiv ℝ A.Z x` has totally null image (`J² = 0`),
    -- integrating `L(θ) = fderiv ℝ (A.Φ θ) x` to `I + θ • J`, so `L(2π) = I` forces `J = 0` and
    -- `L(π) = I`, contradicting `effective_period`.
    let g := S.toExterior.g
    let U : Set Vec4 := S.toExterior.exteriorDomain
    have hU_open : IsOpen U := isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
    have hU_conn : IsConnected U := isConnected_exteriorDomain4 S.toExterior
    have hU_sub_Ω : U ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
      fun _ hy => S.toExterior.Q_sub_Ω₃ hy
    have hgΩ : IsSmoothLorentzianMetric4 g (stationaryCylinder4 S.toExterior.Ω₃) :=
      S.toExterior.vacuum.toIsSmoothLorentzianMetric4
    have hgU : IsSmoothLorentzianMetric4 g U :=
      ⟨hU_open, fun a b => (hgΩ.smooth a b).mono hU_sub_Ω,
       fun y hy => hgΩ.lorentzian y (hU_sub_Ω hy)⟩
    have hpflow := A.periodic_flow.toIsPeriodicKillingFlow4
    obtain ⟨_, _, hZ_ne_orb, _⟩ :=
      hpflow.pushforward_and_norm_const hgΩ hU_open hU_sub_Ω
    have hZ_orb_zero : ∀ s : ℝ, A.Z (A.Φ s x) = 0 := by
      intro s
      by_contra hne
      have hy : A.Φ s x ∈ U := A.periodic_flow.flow_maps s x hx
      have hback := hZ_ne_orb (-s) (A.Φ s x) hy hne
      have hinv : A.Φ (-s) (A.Φ s x) = x := by
        rw [← A.periodic_flow.flow_add (-s) s x hx, neg_add_cancel,
            A.periodic_flow.flow_zero x hx]
      rw [hinv] at hback
      exact hback hZx
    have hfix : ∀ θ : ℝ, A.Φ θ x = x := by
      intro θ; ext μ
      have hd0 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => A.Φ t x μ) 0 s := by
        intro s
        have hd := hpflow.hasDerivAt_flow hU_open hx s μ
        rwa [hZ_orb_zero s, Pi.zero_apply] at hd
      have hconst := is_const_of_deriv_eq_zero (fun s => (hd0 s).differentiableAt)
        (fun s => (hd0 s).deriv) θ 0
      rwa [A.periodic_flow.flow_zero x hx] at hconst
    have hopen_prod : IsOpen (Set.univ ×ˢ U : Set (ℝ × Vec4)) := isOpen_univ.prod hU_open
    have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => A.Φ p.1 p.2)
        (Set.univ ×ˢ U) := contDiffOn_pi.mpr fun μ => A.periodic_flow.flow_smooth μ
    have hΦ_cd_on : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (A.Φ θ) U := fun θ =>
      hΦ_joint_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨trivial, hy⟩
    have hΦ_diff_at : ∀ (θ : ℝ) {y : Vec4}, y ∈ U → DifferentiableAt ℝ (A.Φ θ) y :=
      fun θ {y} hy =>
        (((hΦ_cd_on θ).contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt
          one_ne_zero
    let L : ℝ → Vec4 →L[ℝ] Vec4 := fun θ => fderiv ℝ (A.Φ θ) x
    let J : Vec4 →L[ℝ] Vec4 := fderiv ℝ A.Z x
    have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) A.Z U :=
      contDiffOn_pi.mpr fun μ => A.periodic_flow.killing.smooth μ
    have hZ_d : DifferentiableAt ℝ A.Z x :=
      (((hZ_cd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
    have hJu_apply : ∀ (u : Vec4) (σ : Fin 4),
        J u σ = ∑ μ : Fin 4, u μ * pderiv4 μ (fun z => A.Z z σ) x := by
      intro u σ
      have hcoord : HasFDerivAt (fun z => A.Z z σ)
          ((coordCLM4 σ).comp J) x := (coordCLM4 σ).hasFDerivAt.comp x hZ_d.hasFDerivAt
      have hf := fderiv_apply_eq_sum_pderiv4 (fun z => A.Z z σ) x u
      rw [hcoord.fderiv] at hf
      exact hf
    have hL_zero : L 0 = ContinuousLinearMap.id ℝ Vec4 := by
      have hev : A.Φ 0 =ᶠ[nhds x] (fun y : Vec4 => y) := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        exact A.periodic_flow.flow_zero y hy
      dsimp only [L]; rw [hev.fderiv_eq, fderiv_fun_id]
    have hL_2pi : L (2 * Real.pi) = ContinuousLinearMap.id ℝ Vec4 := by
      have hev : A.Φ (2 * Real.pi) =ᶠ[nhds x] (fun y : Vec4 => y) := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        exact A.periodic_flow.flow_period y hy
      dsimp only [L]; rw [hev.fderiv_eq, fderiv_fun_id]
    have hL_add : ∀ θ₁ θ₂ : ℝ, L (θ₁ + θ₂) = (L θ₁).comp (L θ₂) := by
      intro θ₁ θ₂
      have hev : A.Φ (θ₁ + θ₂) =ᶠ[nhds x] (A.Φ θ₁) ∘ (A.Φ θ₂) := by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        exact A.periodic_flow.flow_add θ₁ θ₂ y hy
      have hd1 : HasFDerivAt (A.Φ θ₁) (L θ₁) (A.Φ θ₂ x) := by
        rw [hfix θ₂]; exact (hΦ_diff_at θ₁ hx).hasFDerivAt
      have hd2 : HasFDerivAt (A.Φ θ₂) (L θ₂) x := (hΦ_diff_at θ₂ hx).hasFDerivAt
      dsimp only [L]; rw [hev.fderiv_eq, (hd1.comp x hd2).fderiv]
    have hvec_hd : ∀ {f : ℝ → Vec4} {w : Vec4} {t₀ : ℝ},
        (∀ τ : Fin 4, HasDerivAt (fun s : ℝ => f s τ) (w τ) t₀) →
        HasDerivAt f w t₀ := by
      intro f w t₀ hτ
      have hsum : HasDerivAt (fun s : ℝ => ∑ τ : Fin 4, (f s τ) • basisVec4 τ)
          (∑ τ : Fin 4, (w τ) • basisVec4 τ) t₀ :=
        HasDerivAt.fun_sum fun τ _ => (hτ τ).smul_const (basisVec4 τ)
      have hfeq : (fun s : ℝ => ∑ τ : Fin 4, (f s τ) • basisVec4 τ) = f := by
        ext s μ; simp [basisVec4_apply]
      have hweq : (∑ τ : Fin 4, (w τ) • basisVec4 τ) = w := by
        ext μ; simp [basisVec4_apply]
      rwa [hfeq, hweq] at hsum
    have hL_deriv : ∀ (θ : ℝ) (u : Vec4) (σ : Fin 4),
        HasDerivAt (fun t : ℝ => L t u σ) (L θ (J u) σ) θ := by
      intro θ u σ
      have hd0_vec : HasDerivAt (fun s : ℝ => L s u) (J u) 0 :=
        hvec_hd fun τ => by
          have hd := hpflow.hasDerivAt_fderiv_zero hU_open hx u τ
          rwa [← hJu_apply u τ] at hd
      have hsh : HasDerivAt (fun t : ℝ => t - θ) 1 θ := by
        simpa using (hasDerivAt_id θ).sub_const θ
      have hcomp_vec : HasDerivAt (fun t : ℝ => L θ (L (t - θ) u))
          (L θ (J u)) θ := by
        have hd0' : HasDerivAt (fun s : ℝ => L s u) (J u) (θ - θ) := by
          rw [sub_self]; exact hd0_vec
        have hinner : HasDerivAt (fun t : ℝ => L (t - θ) u) (J u) θ := by
          simpa only [Function.comp_def, one_smul] using
            HasDerivAt.scomp (h := fun t : ℝ => t - θ) θ hd0' hsh
        exact (L θ).hasFDerivAt.comp_hasDerivAt θ hinner
      have heq_fn : (fun t : ℝ => L θ (L (t - θ) u)) = fun t : ℝ => L t u := by
        ext t ν
        rw [← ContinuousLinearMap.comp_apply, ← hL_add θ (t - θ), add_sub_cancel]
      rw [heq_fn] at hcomp_vec
      exact (coordCLM4 σ).hasFDerivAt.comp_hasDerivAt θ hcomp_vec
    -- Skew-symmetry of `J` wrt `M := g x` and `M(T₀, J u) = 0`.
    let M : Matrix (Fin 4) (Fin 4) ℝ := g x
    have hxΩ : x ∈ stationaryCylinder4 S.toExterior.Ω₃ := hU_sub_Ω hx
    have hM : IsLorentzianMatrix4 M := S.toExterior.vacuum.lorentzian x hxΩ
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
    have hM_sym : ∀ α β : Fin 4, M α β = M β α := fun α β => by
      have := congr_fun (congr_fun hM.symm β) α
      simpa [Matrix.transpose_apply] using this
    have hJ_skew : ∀ u v : Vec4, bilinForm4 M (J u) v + bilinForm4 M u (J v) = 0 := by
      intro u v
      have hkill_x : ∀ α β : Fin 4,
          (∑ ρ : Fin 4, M ρ β * pderiv4 α (fun z => A.Z z ρ) x) +
          (∑ ρ : Fin 4, M α ρ * pderiv4 β (fun z => A.Z z ρ) x) = 0 := by
        intro α β
        have hk := A.periodic_flow.killing.killing x hx α β
        unfold lieDerivMetric4 at hk
        simp only [hZx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hk
        exact hk
      unfold bilinForm4
      have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, J u μ * M μ ν * v ν) =
          ∑ α : Fin 4, ∑ β : Fin 4, u α * v β *
            (∑ ρ : Fin 4, M ρ β * pderiv4 α (fun z => A.Z z ρ) x) := by
        simp_rw [hJu_apply]
        simp only [Fin.sum_univ_four]
        ring
      have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, u μ * M μ ν * J v ν) =
          ∑ α : Fin 4, ∑ β : Fin 4, u α * v β *
            (∑ ρ : Fin 4, M α ρ * pderiv4 β (fun z => A.Z z ρ) x) := by
        simp_rw [hJu_apply]
        simp only [Fin.sum_univ_four]
        ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [← mul_add, hkill_x α β, mul_zero]
    let T₀ : Vec4 := stationaryVec4 x
    have hJT₀ : J T₀ = 0 := by
      ext σ
      rw [Pi.zero_apply, hJu_apply]
      have hcomm := congr_fun (A.periodic_flow.commutes_stationary x hx) σ
      unfold lieBracket4 stationaryVec4 at hcomm
      have hp0 : pderiv4 0 (fun z => A.Z z σ) x = 0 := by
        simpa [basisVec4_apply, pderiv4_const] using hcomm
      unfold T₀ stationaryVec4
      simp [basisVec4_apply, hp0]
    have hT₀_Ju : ∀ u : Vec4, bilinForm4 M T₀ (J u) = 0 := fun u => by
      have h := hJ_skew T₀ u
      rw [hJT₀, bilinForm4_zero_left, zero_add] at h
      exact h
    -- Show `quadForm4 M (J u) = 0` for every `u : Vec4` using ray `x + t • u` as `t → 0⁺`.
    have hJu_null : ∀ u : Vec4, quadForm4 M (J u) = 0 := by
      intro u
      by_cases hJu0 : J u = 0
      · rw [hJu0, quadForm4_zero]
      · let γ : ℝ → Vec4 := fun t => x + t • u
        have hγ_hd : HasDerivAt γ u 0 :=
          hvec_hd fun σ => by
            simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const (u σ)).const_add (x σ)
        have hγ0 : γ 0 = x := by simp [γ]
        have hZγ_hd : HasDerivAt (fun t : ℝ => A.Z (γ t)) (J u) 0 := by
          have hat : HasFDerivAt A.Z J (γ 0) := by rw [hγ0]; exact hZ_d.hasFDerivAt
          exact hat.comp_hasDerivAt 0 hγ_hd
        -- Difference quotient `q_vec t = t⁻¹ • A.Z (γ t) → J u` as `t → 0⁺`.
        let q_vec : ℝ → Vec4 := fun t => t⁻¹ • A.Z (γ t)
        have hq_tend : Tendsto q_vec (nhdsWithin 0 (Set.Ioi 0)) (nhds (J u)) := by
          rw [tendsto_pi_nhds]
          intro σ
          have hσ_hd : HasDerivAt (fun t : ℝ => A.Z (γ t) σ) (J u σ) 0 :=
            (coordCLM4 σ).hasFDerivAt.comp_hasDerivAt 0 hZγ_hd
          have hslope := hσ_hd.tendsto_slope_zero_right
          refine hslope.congr fun t => ?_
          simp [hγ0, hZx, q_vec]
        have hγ_cont : ContinuousAt γ 0 := hγ_hd.continuousAt
        have hγ_in_U : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), γ t ∈ U :=
          nhdsWithin_le_nhds (hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact hU_open.mem_nhds hx))
        have hq_ne_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), q_vec t ≠ 0 :=
          hq_tend.eventually_ne hJu0
        have hgγ_tend : ∀ α β : Fin 4,
            Tendsto (fun t : ℝ => g (γ t) α β) (nhdsWithin 0 (Set.Ioi 0)) (nhds (M α β)) := by
          intro α β
          have hgc : ContinuousAt (fun z => g z α β) x :=
            ((hgU.smooth α β).continuousOn.continuousAt (hU_open.mem_nhds hx))
          have hcomp : ContinuousAt (fun t : ℝ => g (γ t) α β) 0 :=
            ContinuousAt.comp (g := fun z => g z α β) (f := γ) (by rw [hγ0]; exact hgc) hγ_cont
          simpa [hγ0, M] using hcomp.mono_left nhdsWithin_le_nhds
        -- Continuity of `t ↦ quadForm4 (g (γ t)) (q_vec t)` and normalized orbit area as `t → 0⁺`.
        have hquad_tend :
            Tendsto (fun t : ℝ => quadForm4 (g (γ t)) (q_vec t))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (quadForm4 M (J u))) := by
          unfold quadForm4 bilinForm4
          refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
          exact (((tendsto_pi_nhds.mp hq_tend α).mul (hgγ_tend α β)).mul
            (tendsto_pi_nhds.mp hq_tend β))
        have hbilinT_tend :
            Tendsto (fun t : ℝ => bilinForm4 (g (γ t)) (stationaryVec4 (γ t)) (q_vec t))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (bilinForm4 M T₀ (J u))) := by
          unfold bilinForm4 T₀ stationaryVec4
          refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
          exact ((tendsto_const_nhds.mul (hgγ_tend α β)).mul (tendsto_pi_nhds.mp hq_tend β))
        have hknT_tend :
            Tendsto (fun t : ℝ => killingNorm4 stationaryVec4 g (γ t))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (killingNorm4 stationaryVec4 g x)) := by
          unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
          refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
          exact (tendsto_const_nhds.mul (hgγ_tend α β)).mul tendsto_const_nhds
        have horb_tend :
            Tendsto (fun t : ℝ =>
              bilinForm4 (g (γ t)) (stationaryVec4 (γ t)) (q_vec t) ^ 2 -
                killingNorm4 stationaryVec4 g (γ t) * quadForm4 (g (γ t)) (q_vec t))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds (bilinForm4 M T₀ (J u) ^ 2 -
                killingNorm4 stationaryVec4 g x * quadForm4 M (J u))) :=
          (hbilinT_tend.pow 2).sub (hknT_tend.mul hquad_tend)
        have hev_pos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
            0 < quadForm4 (g (γ t)) (q_vec t) ∧
            0 < bilinForm4 (g (γ t)) (stationaryVec4 (γ t)) (q_vec t) ^ 2 -
                killingNorm4 stationaryVec4 g (γ t) * quadForm4 (g (γ t)) (q_vec t) := by
          filter_upwards [self_mem_nhdsWithin, hγ_in_U, hq_ne_ev] with t ht_pos hγU hq_ne
          have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
          have hZ_ne : A.Z (γ t) ≠ 0 := fun h0 => hq_ne (by simp [q_vec, h0])
          obtain ⟨hkn_pos, horb_pos⟩ :=
            (A.spacelike_and_orbit_area_pos_off_axis (γ t) hγU).2.2 hZ_ne
          have hZ_eq : A.Z (γ t) = t • q_vec t := by
            dsimp only [q_vec]; rw [smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
          have hkn_eq : killingNorm4 A.Z g (γ t) = t ^ 2 * quadForm4 (g (γ t)) (q_vec t) := by
            change quadForm4 (g (γ t)) (A.Z (γ t)) = _
            rw [hZ_eq, quadForm4_smul]
          have horb_eq : orbitAreaInvariant4 stationaryVec4 A.Z g (γ t) =
              t ^ 2 * (bilinForm4 (g (γ t)) (stationaryVec4 (γ t)) (q_vec t) ^ 2 -
                killingNorm4 stationaryVec4 g (γ t) * quadForm4 (g (γ t)) (q_vec t)) := by
            unfold orbitAreaInvariant4
            rw [hkn_eq, hZ_eq, bilinForm4_smul_right]
            ring
          have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
          rw [hkn_eq] at hkn_pos
          rw [horb_eq] at horb_pos
          exact ⟨pos_of_mul_pos_right hkn_pos (le_of_lt ht2),
                 pos_of_mul_pos_right horb_pos (le_of_lt ht2)⟩
        have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        have hge : 0 ≤ quadForm4 M (J u) :=
          ge_of_tendsto hquad_tend (hev_pos.mono fun _ h => le_of_lt h.1)
        have hge_orb : 0 ≤ bilinForm4 M T₀ (J u) ^ 2 -
            killingNorm4 stationaryVec4 g x * quadForm4 M (J u) :=
          ge_of_tendsto horb_tend (hev_pos.mono fun _ h => le_of_lt h.2)
        rw [hT₀_Ju u, zero_pow two_ne_zero, zero_sub] at hge_orb
        have hle : quadForm4 M (J u) ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have : killingNorm4 stationaryVec4 g x * quadForm4 M (J u) > 0 := mul_pos hpos hgt
          linarith
        linarith
    -- Polarize `quadForm4 M (J u) = 0` to get `bilinForm4 M (J u) (J v) = 0`, hence `J (J v) = 0`.
    have hJ_sq_zero : ∀ v : Vec4, J (J v) = 0 := by
      intro v
      have hM_jv : M *ᵥ (J (J v)) = 0 := by
        ext μ
        rw [Pi.zero_apply]
        have hpol : bilinForm4 M (J (basisVec4 μ)) (J v) = 0 := by
          have hsum := hJu_null (basisVec4 μ + v)
          rw [map_add] at hsum
          change bilinForm4 M (J (basisVec4 μ) + J v) (J (basisVec4 μ) + J v) = 0 at hsum
          simp only [bilinForm4_add_left, bilinForm4_add_right,
            show bilinForm4 M (J (basisVec4 μ)) (J (basisVec4 μ)) = 0 from hJu_null _,
            show bilinForm4 M (J v) (J v) = 0 from hJu_null _,
            bilinForm4_symm hM.symm (J v) (J (basisVec4 μ))] at hsum
          linarith
        have hsk := hJ_skew (basisVec4 μ) (J v)
        rw [hpol, zero_add] at hsk
        have hbv_eq : bilinForm4 M (basisVec4 μ) (J (J v)) = (M *ᵥ (J (J v))) μ := by
          unfold bilinForm4 Matrix.mulVec dotProduct
          simp [basisVec4_apply]
        rwa [← hbv_eq]
      have := congr_arg (M⁻¹ *ᵥ ·) hM_jv
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec] at this
    -- Integrate `(d/dθ)(L θ (J u)) = L θ (J (J u)) = 0` and `(d/dθ)(L θ u) = J u`.
    have hL_Ju_const : ∀ (θ : ℝ) (u : Vec4), L θ (J u) = J u := by
      intro θ u; ext σ
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => L s (J u) σ) 0 t := by
        intro t
        have h := hL_deriv t (J u) σ
        rwa [hJ_sq_zero u, map_zero, Pi.zero_apply] at h
      have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) θ 0
      rwa [hL_zero, ContinuousLinearMap.id_apply] at hc
    have hL_aff : ∀ (θ : ℝ) (u : Vec4), L θ u = u + θ • J u := by
      intro θ u; ext σ
      let φ : ℝ → ℝ := fun t => L t u σ - t * J u σ
      have hd : ∀ t : ℝ, HasDerivAt φ 0 t := by
        intro t
        have h1 := hL_deriv t u σ
        rw [hL_Ju_const t u] at h1
        have h2 : HasDerivAt (fun s : ℝ => s * J u σ) (1 * J u σ) t :=
          (hasDerivAt_id t).mul_const (J u σ)
        simpa [φ] using h1.fun_sub h2
      have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) θ 0
      dsimp only [φ] at hc
      rw [hL_zero, ContinuousLinearMap.id_apply, zero_mul, sub_zero] at hc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hJ_zero : ∀ u : Vec4, J u = 0 := by
      intro u
      have h2pi := hL_aff (2 * Real.pi) u
      rw [hL_2pi, ContinuousLinearMap.id_apply] at h2pi
      ext σ
      have hσ := congr_fun h2pi σ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hσ ⊢
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hpi_ne (by linarith)
    have hL_pi_id : ∀ u : Vec4, L Real.pi u = u := fun u => by
      rw [hL_aff Real.pi u, hJ_zero u, smul_zero, add_zero]
    have hjac_pi : jacobianMat4 (A.Φ Real.pi) x = 1 := by
      ext m a
      rw [jacobianMat4_eq_fderiv_apply (hΦ_diff_at Real.pi hx) m a]
      change (L Real.pi (basisVec4 a)) m = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
      rw [hL_pi_id (basisVec4 a), basisVec4_apply, Matrix.one_apply]
    have hΦ_pi_iso : ∀ y ∈ U, pullbackSym2_4 (A.Φ Real.pi) g y = g y := by
      intro y hy
      ext a b
      rw [pullbackSym2_4_apply]
      have hiso := hpflow.isometry hgΩ hU_open hU_sub_Ω Real.pi hy (basisVec4 a) (basisVec4 b)
      have hbasis : bilinForm4 (g y) (basisVec4 a) (basisVec4 b) = g y a b := by
        unfold bilinForm4; simp [basisVec4_apply]
      rw [← hbasis, ← hiso]
      unfold bilinForm4
      have hd := hΦ_diff_at Real.pi hy
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [jacobianMat4_eq_fderiv_apply hd m a, jacobianMat4_eq_fderiv_apply hd n b]
    have hall_fix := isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      hgU hU_open hU_conn.isPreconnected Subset.rfl
      (fun m => ((coordCLM4 m).contDiff.comp_contDiffOn (hΦ_cd_on Real.pi)).of_le (by simp))
      (fun y hy => A.periodic_flow.flow_maps Real.pi y hy)
      hΦ_pi_iso hx (hfix Real.pi) hjac_pi
    obtain ⟨y_ne, hy_ne_U, hy_ne⟩ :=
      A.periodic_flow.effective_period Real.pi Real.pi_pos (by linarith [Real.pi_pos])
    exact hy_ne (hall_fix y_ne hy_ne_U)
  · -- Case `g_x(T, T) = 0` (`x ∈ S.toExterior.ergosurface`):
    exact ergosurface_killing_ne_zero4 S.toExterior
      S.toExterior.isOpen_Q (isConnected_Q4 S.toExterior) Subset.rfl
      A.periodic_flow hx ⟨hx, heq0.symm⟩ hZx

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
