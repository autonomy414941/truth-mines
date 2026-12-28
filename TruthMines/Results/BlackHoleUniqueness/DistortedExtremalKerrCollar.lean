module

public import TruthMines.Results.BlackHoleUniqueness.WeylErnstPullback

/-!
# Two-Sided Horizon Collar Geometry and Simultaneous North/South Pole Regularity

Proves the two-sided open horizon collar and simultaneous North/South Pole regularity
(zero conical deficit and zero NUT twist) lemmas for the finite-multipole `C^∞` 4D pure-vacuum
family `distortedExtremalKerrMetric4 a₀ N q`:
1. `dekBs_eq_distortedExtremalKerrB` and `exists_twoSidedCollar_distortedExtremalKerrDomain4`
2. `hasDerivAt_dekNum33_pole` and `dek_pole_entries_and_num33`
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Denominator identity and two-sided open horizon collar -/

lemma dekBs_eq_distortedExtremalKerrB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekBs a₀ N q r y = distortedExtremalKerrB a₀ N q r y := by
  set p2 := weylReducedPhi N q r y
  set s2 := weylReducedSigma N q r y
  set Phi := r ^ 2 * p2
  have hPhi_eq : weylPotentialPhi N q r y = Phi := weylPotentialPhi_eq_r_sq_mul N q r y
  have hSig_eq : weylPotentialSigma N q r y = r ^ 2 * s2 :=
    weylPotentialSigma_eq_r_sq_mul N q r y
  set sh := dekSh N q r y
  set ch := dekCh N q r y
  set E := Real.exp Phi
  set Ei := Real.exp (-Phi)
  have hEEi : E * Ei - 1 = 0 := by dsimp [E, Ei]; rw [← Real.exp_add]; simp
  have hr2sh : r ^ 2 * sh = E - Ei := by
    dsimp [sh, dekSh, E, Ei, p2, Phi]
    have h1 := mul_expSlope (r ^ 2 * weylReducedPhi N q r y)
    have h2 := mul_expSlope (-(r ^ 2 * weylReducedPhi N q r y))
    linarith
  have hr4sh2 : r ^ 4 * sh ^ 2 = (E - Ei) ^ 2 := by
    calc
      r ^ 4 * sh ^ 2 = (r ^ 2 * sh) ^ 2 := by ring
      _ = (E - Ei) ^ 2 := by rw [hr2sh]
  have hE2 : Real.exp (2 * Phi) = E ^ 2 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi2 : Real.exp (-2 * Phi) = Ei ^ 2 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [distortedExtremalKerrB_eq_Bh]
  unfold dekBs dekDB weylErnstX weylErnstC weylErnstS
  rw [hPhi_eq, hSig_eq, hE2, hEi2]
  change (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) +
      r ^ 2 * ((1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
        (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
        4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)) =
    (r + 2 * a₀ * (r ^ 2 * s2) + a₀) ^ 2 +
      (y * ((1 / 2 : ℝ) * a₀ * (E ^ 2 + Ei ^ 2)) +
        (1 / 2 : ℝ) * a₀ * (E ^ 2 - Ei ^ 2)) ^ 2
  have hsub : r ^ 2 * ((1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
        (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
        4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)) =
      (1 / 4 : ℝ) * a₀ ^ 2 * (y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) *
        (4 * y + y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) +
        4 * a₀ * (r ^ 2 * s2) * (a₀ + r + a₀ * (r ^ 2 * s2)) := by ring
  rw [hsub, hr4sh2, hr2sh]
  dsimp [ch, dekCh, E, Ei, Phi, p2]
  linear_combination
    (-(a₀ ^ 2 * y * ((Real.exp (r ^ 2 * weylReducedPhi N q r y)) ^ 2 * y +
      (Real.exp (r ^ 2 * weylReducedPhi N q r y)) ^ 2 -
      Real.exp (r ^ 2 * weylReducedPhi N q r y) *
        Real.exp (-(r ^ 2 * weylReducedPhi N q r y)) * y +
      (Real.exp (-(r ^ 2 * weylReducedPhi N q r y))) ^ 2 * y -
      (Real.exp (-(r ^ 2 * weylReducedPhi N q r y))) ^ 2 + y))) * hEEi

lemma distortedExtremalKerrB_at_horizon (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    distortedExtremalKerrB a₀ N q 0 y = extKerrGamma0 a₀ y := by
  rw [← dekBs_eq_distortedExtremalKerrB]
  unfold dekBs extKerrGamma0
  ring

lemma nhekHorizon4_subset_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    nhekHorizon4 ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  rw [hx.1, distortedExtremalKerrB_at_horizon]
  unfold extKerrGamma0
  positivity

/-- Uniform two-sided open collar `{x = (v, r, y, φ) | |r| < r_* ∧ |y| < 1}` around the degenerate
Killing horizon `nhekHorizon4` inside `distortedExtremalKerrDomain4 a₀ N q`. -/
theorem exists_twoSidedCollar_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      {x : Vec4 | |x 1| < r_star ∧ |x 2| < 1} ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => |dekDB a₀ N q p.1 p.2|) K :=
    (continuous_abs.comp (contDiff_dekDB a₀ N q).continuous).continuousOn
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  let M : ℝ := |dekDB a₀ N q p₀.1 p₀.2| + 1
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [abs_nonneg (dekDB a₀ N q p₀.1 p₀.2)]
  let r_star : ℝ := min (min 1 (a₀ / 2)) (a₀ ^ 2 / (8 * M))
  have hr_star_pos : 0 < r_star := by
    dsimp [r_star]
    refine lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨r_star, hr_star_pos, ?_⟩
  intro x ⟨hx1, hx2⟩
  have hr_min1 : |x 1| < min 1 (a₀ / 2) := lt_of_lt_of_le hx1 (min_le_left _ _)
  have hr1 : |x 1| < 1 := lt_of_lt_of_le hr_min1 (min_le_left _ _)
  have hra : |x 1| < a₀ / 2 := lt_of_lt_of_le hr_min1 (min_le_right _ _)
  have hrM : |x 1| < a₀ ^ 2 / (8 * M) := lt_of_lt_of_le hx1 (min_le_right _ _)
  have hmemK : (x 1, x 2) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [(abs_lt.mp hr1).1]
    · linarith [(abs_lt.mp hr1).2]
    · linarith [(abs_lt.mp hx2).1]
    · linarith [(abs_lt.mp hx2).2]
  have habs_le : |dekDB a₀ N q (x 1) (x 2)| ≤ M := by
    have hle := isMaxOn_iff.mp hp₀_max (x 1, x 2) hmemK
    dsimp [M] at hle ⊢
    linarith
  have hdb_ge : -M ≤ dekDB a₀ N q (x 1) (x 2) := neg_le_of_abs_le habs_le
  have hr2_le : (x 1) ^ 2 ≤ |x 1| := by
    have h0 : 0 ≤ |x 1| := abs_nonneg (x 1)
    have hsq : (x 1) ^ 2 = |x 1| * |x 1| := by rw [← sq, sq_abs]
    nlinarith
  have hr2M : (x 1) ^ 2 * M < a₀ ^ 2 / 8 := by
    have h1 : (x 1) ^ 2 * M ≤ |x 1| * M := mul_le_mul_of_nonneg_right hr2_le (le_of_lt hM_pos)
    have h2 : |x 1| * M < (a₀ ^ 2 / (8 * M)) * M := mul_lt_mul_of_pos_right hrM hM_pos
    have h3 : (a₀ ^ 2 / (8 * M)) * M = a₀ ^ 2 / 8 := by
      field_simp [ne_of_gt hM_pos]
    linarith
  have ha_sq : a₀ ^ 2 / 4 < (a₀ + x 1) ^ 2 := by
    have hlow : -(a₀ / 2) < x 1 := (abs_lt.mp hra).1
    nlinarith
  have hprod_ge : -((x 1) ^ 2 * M) ≤ (x 1) ^ 2 * dekDB a₀ N q (x 1) (x 2) := by
    have h := mul_le_mul_of_nonneg_left hdb_ge (sq_nonneg (x 1))
    linarith
  refine ⟨hx2, ?_⟩
  rw [← dekBs_eq_distortedExtremalKerrB]
  unfold dekBs
  nlinarith [sq_nonneg (a₀ * x 2)]

/-! ### 2. Simultaneous North/South Pole regularity -/

def dekNum33 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  r ^ 2 * weylErnstDt a₀ N q r y -
    4 * a₀ ^ 2 * (Real.exp (2 * weylPotentialU N q r y)) ^ 2 * weylErnstA a₀ N q r y +
    8 * a₀ * r * Real.exp (2 * weylPotentialU N q r y) * weylErnstCt a₀ N q r y

lemma hasDerivAt_dekNum33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (dekNum33 a₀ N q r) (-2 * (distortedExtremalKerrB a₀ N q r 1) ^ 2) 1 ∧
    HasDerivAt (dekNum33 a₀ N q r) (2 * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2) (-1) := by
  have hpair_y : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (r, y)) :=
    contDiff_const.prodMk contDiff_id
  have hU_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialU N q r y)
      (deriv (fun y => weylPotentialU N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialU_2d N q).comp hpair_y).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hPhi_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialPhi N q r y)
      (deriv (fun y => weylPotentialPhi N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialPhi_2d N q).comp hpair_y).contDiffAt.differentiableAt
      (by simp)).hasDerivAt
  have hSig_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialSigma N q r y)
      (deriv (fun y => weylPotentialSigma N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialSigma_2d N q).comp hpair_y).contDiffAt.differentiableAt
      (by simp)).hasDerivAt
  have hgen : ∀ y₀ : ℝ,
      let U₀ := weylPotentialU N q r y₀
      let P₀ := weylPotentialPhi N q r y₀
      let S₀ := weylPotentialSigma N q r y₀
      let Uy := deriv (fun y => weylPotentialU N q r y) y₀
      let Py := deriv (fun y => weylPotentialPhi N q r y) y₀
      let Sy := deriv (fun y => weylPotentialSigma N q r y) y₀
      let X₀ := r + 2 * a₀ * S₀
      let dX := 2 * a₀ * Sy
      let E2P := Real.exp (2 * P₀)
      let EM2P := Real.exp (-2 * P₀)
      let E4P := Real.exp (4 * P₀)
      let EM4P := Real.exp (-4 * P₀)
      let E2U := Real.exp (2 * U₀)
      let C₀ := (1 / 2 : ℝ) * a₀ * (E2P + EM2P)
      let dC := (1 / 2 : ℝ) * a₀ * (2 * Py * E2P - 2 * Py * EM2P)
      let Sh₀ := (1 / 2 : ℝ) * a₀ * (E2P - EM2P)
      let dSh := (1 / 2 : ℝ) * a₀ * (2 * Py * E2P + 2 * Py * EM2P)
      let A₀ := X₀ ^ 2 - (1 - y₀ ^ 2) * C₀ ^ 2
      let dA := 2 * X₀ * dX - (-2 * y₀ * C₀ ^ 2 + (1 - y₀ ^ 2) * (2 * C₀ * dC))
      let Ct₀ := a₀ * (1 - y₀ ^ 2) * C₀ + X₀ * (C₀ + y₀ * Sh₀)
      let dCt := a₀ * (-2 * y₀ * C₀ + (1 - y₀ ^ 2) * dC) +
        dX * (C₀ + y₀ * Sh₀) + X₀ * (dC + Sh₀ + y₀ * dSh)
      let dDt := -(1 / 4 : ℝ) * a₀ ^ 2 *
          ((4 * (1 + y₀) ^ 3 * E4P + (1 + y₀) ^ 4 * (4 * Py * E4P)) +
           (-4 * (1 - y₀) ^ 3 * EM4P + (1 - y₀) ^ 4 * (-4 * Py * EM4P))) +
        (-2 * y₀) * ((2 * a₀ + X₀) ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y₀ ^ 2)) +
        (1 - y₀ ^ 2) * (2 * (2 * a₀ + X₀) * dX - (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀))
      HasDerivAt (dekNum33 a₀ N q r)
        (r ^ 2 * dDt -
          4 * a₀ ^ 2 * (2 * E2U * (2 * Uy * E2U) * A₀ + E2U ^ 2 * dA) +
          8 * a₀ * r * ((2 * Uy * E2U) * Ct₀ + E2U * dCt)) y₀ := by
    intro y₀
    dsimp only
    have hy : HasDerivAt (fun y : ℝ => y) 1 y₀ := hasDerivAt_id y₀
    have h1my2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y₀) y₀ := by
      convert (hasDerivAt_const y₀ (1 : ℝ)).sub (hy.pow 2) using 1
      ring
    have h1py4 : HasDerivAt (fun y : ℝ => (1 + y) ^ 4) (4 * (1 + y₀) ^ 3) y₀ := by
      convert (hy.const_add (1 : ℝ)).pow 4 using 1
      ring
    have h1my4 : HasDerivAt (fun y : ℝ => (1 - y) ^ 4) (-4 * (1 - y₀) ^ 3) y₀ := by
      convert ((hasDerivAt_const y₀ (1 : ℝ)).fun_sub hy).pow 4 using 1
      ring
    have hE2U : HasDerivAt (fun y => Real.exp (2 * weylPotentialU N q r y))
        (2 * deriv (fun y => weylPotentialU N q r y) y₀ *
          Real.exp (2 * weylPotentialU N q r y₀)) y₀ := by
      convert ((hU_diff y₀).const_mul 2).exp using 1; ring
    have hE2P : HasDerivAt (fun y => Real.exp (2 * weylPotentialPhi N q r y))
        (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul 2).exp using 1; ring
    have hEM2P : HasDerivAt (fun y => Real.exp (-2 * weylPotentialPhi N q r y))
        (-2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul (-2)).exp using 1; ring
    have hE4P : HasDerivAt (fun y => Real.exp (4 * weylPotentialPhi N q r y))
        (4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (4 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul 4).exp using 1; ring
    have hEM4P : HasDerivAt (fun y => Real.exp (-4 * weylPotentialPhi N q r y))
        (-4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-4 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul (-4)).exp using 1; ring
    have hX : HasDerivAt (fun y => weylErnstX a₀ N q r y)
        (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) y₀ := by
      unfold weylErnstX
      convert ((hSig_diff y₀).const_mul (2 * a₀)).const_add r using 1
    have hC : HasDerivAt (fun y => weylErnstC a₀ N q r y)
        ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀) -
          2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀))) y₀ := by
      unfold weylErnstC
      convert (hE2P.fun_add hEM2P).const_mul ((1 / 2 : ℝ) * a₀) using 1; ring
    have hSh : HasDerivAt (fun y => weylErnstS a₀ N q r y)
        ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀) +
          2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀))) y₀ := by
      unfold weylErnstS
      convert (hE2P.fun_sub hEM2P).const_mul ((1 / 2 : ℝ) * a₀) using 1; ring
    have hC2 : HasDerivAt (fun y => (weylErnstC a₀ N q r y) ^ 2)
        (2 * weylErnstC a₀ N q r y₀ *
          ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀)))) y₀ := by
      convert hC.pow 2 using 1; ring
    have hA : HasDerivAt (fun y => weylErnstA a₀ N q r y)
        (2 * weylErnstX a₀ N q r y₀ * (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
          (-2 * y₀ * (weylErnstC a₀ N q r y₀) ^ 2 +
            (1 - y₀ ^ 2) * (2 * weylErnstC a₀ N q r y₀ *
              ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (2 * weylPotentialPhi N q r y₀) -
                2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (-2 * weylPotentialPhi N q r y₀)))))) y₀ := by
      unfold weylErnstA
      convert (hX.pow 2).fun_sub (h1my2.fun_mul hC2) using 1; ring
    have hCt : HasDerivAt (fun y => weylErnstCt a₀ N q r y)
        (a₀ * (-2 * y₀ * weylErnstC a₀ N q r y₀ +
          (1 - y₀ ^ 2) * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀)))) +
          (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) *
            (weylErnstC a₀ N q r y₀ + y₀ * weylErnstS a₀ N q r y₀) +
          weylErnstX a₀ N q r y₀ *
            (((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) -
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀))) +
              weylErnstS a₀ N q r y₀ +
              y₀ * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (2 * weylPotentialPhi N q r y₀) +
                2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (-2 * weylPotentialPhi N q r y₀))))) y₀ := by
      have h1 : HasDerivAt (fun y => a₀ * (1 - y ^ 2) * weylErnstC a₀ N q r y)
          (a₀ * (-2 * y₀ * weylErnstC a₀ N q r y₀ +
            (1 - y₀ ^ 2) * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) -
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀))))) y₀ := by
        convert ((h1my2.const_mul a₀).fun_mul hC) using 1; ring
      have h2 : HasDerivAt (fun y => weylErnstC a₀ N q r y + y * weylErnstS a₀ N q r y)
          (((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀))) +
            weylErnstS a₀ N q r y₀ +
            y₀ * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) +
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀)))) y₀ := by
        convert hC.fun_add (hy.fun_mul hSh) using 1; ring
      unfold weylErnstCt
      convert h1.fun_add (hX.fun_mul h2) using 1; ring
    have hDt : HasDerivAt (fun y => weylErnstDt a₀ N q r y)
        (-(1 / 4 : ℝ) * a₀ ^ 2 *
          ((4 * (1 + y₀) ^ 3 * Real.exp (4 * weylPotentialPhi N q r y₀) +
            (1 + y₀) ^ 4 * (4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (4 * weylPotentialPhi N q r y₀))) +
           (-4 * (1 - y₀) ^ 3 * Real.exp (-4 * weylPotentialPhi N q r y₀) +
            (1 - y₀) ^ 4 * (-4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-4 * weylPotentialPhi N q r y₀)))) +
        (-2 * y₀) * ((2 * a₀ + weylErnstX a₀ N q r y₀) ^ 2 -
          (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y₀ ^ 2)) +
        (1 - y₀ ^ 2) * (2 * (2 * a₀ + weylErnstX a₀ N q r y₀) *
          (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
          (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀))) y₀ := by
      have hp1 := (h1py4.fun_mul hE4P).fun_add (h1my4.fun_mul hEM4P)
      have hx2 : HasDerivAt (fun y => (2 * a₀ + weylErnstX a₀ N q r y) ^ 2 -
          (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2))
          (2 * (2 * a₀ + weylErnstX a₀ N q r y₀) *
            (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
            (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀)) y₀ := by
        convert ((hX.const_add (2 * a₀)).pow 2).fun_sub
          (h1my2.const_mul ((1 / 2 : ℝ) * a₀ ^ 2)) using 1; ring
      unfold weylErnstDt
      convert (hp1.const_mul (-(1 / 4 : ℝ) * a₀ ^ 2)).fun_add (h1my2.fun_mul hx2) using 1; ring
    have hE2U_sq : HasDerivAt (fun y => (Real.exp (2 * weylPotentialU N q r y)) ^ 2)
        (2 * Real.exp (2 * weylPotentialU N q r y₀) *
          (2 * deriv (fun y => weylPotentialU N q r y) y₀ *
            Real.exp (2 * weylPotentialU N q r y₀))) y₀ := by
      convert hE2U.pow 2 using 1; ring
    have ht1 := hDt.const_mul (r ^ 2)
    have ht2 := (hE2U_sq.fun_mul hA).const_mul (4 * a₀ ^ 2)
    have ht3 := (hE2U.fun_mul hCt).const_mul (8 * a₀ * r)
    have hsum := (ht1.fun_sub ht2).fun_add ht3
    have hfn : (fun y => r ^ 2 * weylErnstDt a₀ N q r y -
        4 * a₀ ^ 2 * ((Real.exp (2 * weylPotentialU N q r y)) ^ 2 * weylErnstA a₀ N q r y) +
        8 * a₀ * r * (Real.exp (2 * weylPotentialU N q r y) * weylErnstCt a₀ N q r y)) =
        dekNum33 a₀ N q r := by
      ext y; unfold dekNum33; ring
    rw [hfn] at hsum
    exact hsum
  refine ⟨?_, ?_⟩
  · -- y = +1
    set uN := weylPotentialU N q r 1
    have hPhiN : weylPotentialPhi N q r 1 = uN := by
      dsimp [uN]
      rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one, ← weylPotentialU_eq_r_sq_mul]
    have hSigN : weylPotentialSigma N q r 1 = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_one, mul_zero]
    have hp_y := weylPotential_pde_phi_y N q r 1
    have hs_y := weylPotential_pde_sigma_y N q r 1
    have hp_r := weylPotential_pde_phi_r N q r 1
    have hsr : deriv (fun y => weylPotentialSigma N q r y) 1 =
        r * deriv (fun s => weylPotentialU N q s 1) r := by
      rw [hs_y, hp_r]; ring
    convert hgen 1 using 1
    unfold distortedExtremalKerrB
    rw [show weylPotentialU N q r 1 = uN from rfl, hPhiN, hSigN, hp_y, hsr]
    set E := Real.exp (2 * uN)
    set Ei := Real.exp (-2 * uN)
    have hE4 : Real.exp (4 * uN) = E ^ 2 := by
      dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
    have hEM4 : Real.exp (-4 * uN) = Ei ^ 2 := by
      dsimp [Ei]; rw [sq, ← Real.exp_add]; ring_nf
    have hEEi : E * Ei - 1 = 0 := by
      dsimp [E, Ei]; rw [← Real.exp_add]; simp
    rw [hE4, hEM4]
    linear_combination
      (4 * E ^ 2 * a₀ ^ 4 + 2 * E * Ei * a₀ ^ 4 + 2 * a₀ ^ 4 +
        8 * a₀ ^ 3 * r + 4 * a₀ ^ 2 * r ^ 2) * hEEi
  · -- y = -1
    set uS := weylPotentialU N q r (-1)
    have hPhiS : weylPotentialPhi N q r (-1) = -uS := by
      dsimp [uS]
      rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
        ← weylPotentialU_eq_r_sq_mul]
    have hSigS : weylPotentialSigma N q r (-1) = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_neg_one, mul_zero]
    have hp_y := weylPotential_pde_phi_y N q r (-1)
    have hs_y := weylPotential_pde_sigma_y N q r (-1)
    have hp_r := weylPotential_pde_phi_r N q r (-1)
    have hsr : deriv (fun y => weylPotentialSigma N q r y) (-1) =
        -(r * deriv (fun s => weylPotentialU N q s (-1)) r) := by
      rw [hs_y, hp_r]; ring
    convert hgen (-1) using 1
    unfold distortedExtremalKerrB
    dsimp only
    rw [show weylPotentialU N q r (-1) = uS from rfl, hPhiS, hSigS, hp_y, hsr]
    have hneg2 : 2 * -uS = -2 * uS := by ring
    have hnegm2 : -2 * -uS = 2 * uS := by ring
    have hneg4 : 4 * -uS = -4 * uS := by ring
    have hnegm4 : -4 * -uS = 4 * uS := by ring
    rw [hneg2, hnegm2, hneg4, hnegm4]
    set E := Real.exp (2 * uS)
    set Ei := Real.exp (-2 * uS)
    have hE4 : Real.exp (4 * uS) = E ^ 2 := by
      dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
    have hEM4 : Real.exp (-4 * uS) = Ei ^ 2 := by
      dsimp [Ei]; rw [sq, ← Real.exp_add]; ring_nf
    have hEEi : E * Ei - 1 = 0 := by
      dsimp [E, Ei]; rw [← Real.exp_add]; simp
    rw [hE4, hEM4]
    linear_combination
      (-(4 * E ^ 2 * a₀ ^ 4 + 2 * E * Ei * a₀ ^ 4 + 2 * a₀ ^ 4 +
        8 * a₀ ^ 3 * r + 4 * a₀ ^ 2 * r ^ 2)) * hEEi

lemma dek_pole_entries_and_num33 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (v r φ : ℝ) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    G (mkVec4 v r 1 φ) 0 3 = 0 ∧
    G (mkVec4 v r 1 φ) 1 3 = 0 ∧
    G (mkVec4 v r 1 φ) 3 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 0 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 1 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 3 3 = 0 ∧
    dekNum33 a₀ N q r 1 = 0 ∧
    dekNum33 a₀ N q r (-1) = 0 ∧
    weylPotentialV N q r 1 = 0 ∧
    weylPotentialV N q r (-1) = 0 := by
  dsimp only
  set uN := weylPotentialU N q r 1
  have hPhiN : weylPotentialPhi N q r 1 = uN := by
    dsimp [uN]
    rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one, ← weylPotentialU_eq_r_sq_mul]
  have hSigN : weylPotentialSigma N q r 1 = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_one, mul_zero]
  have hVN : weylPotentialV N q r 1 = 0 := by
    rw [weylPotentialV_eq_r_pow4_mul, weylReducedV_pole_one, mul_zero]
  have hAN : weylErnstA a₀ N q r 1 = r ^ 2 := by
    unfold weylErnstA weylErnstX weylErnstC; rw [hPhiN, hSigN]; ring
  have hCtN : weylErnstCt a₀ N q r 1 = a₀ * r * Real.exp (2 * uN) := by
    unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hPhiN, hSigN]; ring
  have hDtN : weylErnstDt a₀ N q r 1 = -4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 := by
    unfold weylErnstDt weylErnstX; rw [hPhiN, hSigN]
    have h4 : Real.exp (4 * uN) = (Real.exp (2 * uN)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h4]; ring
  set uS := weylPotentialU N q r (-1)
  have hPhiS : weylPotentialPhi N q r (-1) = -uS := by
    dsimp [uS]
    rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
      ← weylPotentialU_eq_r_sq_mul]
  have hSigS : weylPotentialSigma N q r (-1) = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_neg_one, mul_zero]
  have hVS : weylPotentialV N q r (-1) = 0 := by
    rw [weylPotentialV_eq_r_pow4_mul, weylReducedV_pole_neg_one, mul_zero]
  have hAS : weylErnstA a₀ N q r (-1) = r ^ 2 := by
    unfold weylErnstA weylErnstX weylErnstC; rw [hPhiS, hSigS]; ring
  have hCtS : weylErnstCt a₀ N q r (-1) = a₀ * r * Real.exp (2 * uS) := by
    unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hPhiS, hSigS]
    have hneg : -2 * -uS = 2 * uS := by ring
    rw [hneg]; ring
  have hDtS : weylErnstDt a₀ N q r (-1) = -4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 := by
    unfold weylErnstDt weylErnstX; rw [hPhiS, hSigS]
    have hneg : -4 * -uS = 4 * uS := by ring
    have h4 : Real.exp (4 * uS) = (Real.exp (2 * uS)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hneg, h4]; ring
  have hentN := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r 1 φ)
  simp only [mkVec4_one, mkVec4_two] at hentN
  have hG03_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 0 3 = 0 := by
    rw [hentN.2.2.2.1]; change a₀ * r * (4 * a₀ * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1 +
      r * weylErnstDt a₀ N q r 1) / (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) = 0
    rw [hCtN, hDtN]; ring
  have hG33_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 3 3 = 0 := by
    rw [hentN.2.2.2.2.2.2.1]
    change (r ^ 2 * weylErnstDt a₀ N q r 1 - 4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 *
        weylErnstA a₀ N q r 1 + 8 * a₀ * r * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1) /
      (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) = 0
    rw [hAN, hCtN, hDtN]; ring
  have hG13_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 = 0 := by
    by_cases hr : r = 0
    · subst hr
      simp only [distortedExtremalKerrMetric4, dekF13, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_one, mkVec4_two]
      ring
    · have hmul := hentN.2.2.2.2.2.2.2.1
      change r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 =
        (-a₀ * r * weylErnstDt a₀ N q r 1 -
          2 * a₀ * (2 * a₀ + r) * (Real.exp (2 * uN)) ^ 2 * weylErnstA a₀ N q r 1 +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1) /
        (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) at hmul
      rw [hAN, hCtN, hDtN] at hmul
      have h0 : r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 = 0 := by
        rw [hmul]; ring
      exact (mul_eq_zero.mp h0).resolve_left hr
  clear hentN
  have hentS := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r (-1) φ)
  simp only [mkVec4_one, mkVec4_two] at hentS
  have hG03_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 0 3 = 0 := by
    rw [hentS.2.2.2.1]; change a₀ * r * (4 * a₀ * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1) +
      r * weylErnstDt a₀ N q r (-1)) /
      (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) = 0
    rw [hCtS, hDtS]; ring
  have hG33_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 3 3 = 0 := by
    rw [hentS.2.2.2.2.2.2.1]
    change (r ^ 2 * weylErnstDt a₀ N q r (-1) - 4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 *
        weylErnstA a₀ N q r (-1) + 8 * a₀ * r * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1)) /
      (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) = 0
    rw [hAS, hCtS, hDtS]; ring
  have hG13_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 = 0 := by
    by_cases hr : r = 0
    · subst hr
      simp only [distortedExtremalKerrMetric4, dekF13, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_one, mkVec4_two]
      ring
    · have hmul := hentS.2.2.2.2.2.2.2.1
      change r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 =
        (-a₀ * r * weylErnstDt a₀ N q r (-1) -
          2 * a₀ * (2 * a₀ + r) * (Real.exp (2 * uS)) ^ 2 * weylErnstA a₀ N q r (-1) +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1)) /
        (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) at hmul
      rw [hAS, hCtS, hDtS] at hmul
      have h0 : r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 = 0 := by
        rw [hmul]; ring
      exact (mul_eq_zero.mp h0).resolve_left hr
  clear hentS
  have hNum33_N : dekNum33 a₀ N q r 1 = 0 := by
    unfold dekNum33
    change r ^ 2 * weylErnstDt a₀ N q r 1 -
      4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 * weylErnstA a₀ N q r 1 +
      8 * a₀ * r * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1 = 0
    rw [hAN, hCtN, hDtN]; ring
  have hNum33_S : dekNum33 a₀ N q r (-1) = 0 := by
    unfold dekNum33
    change r ^ 2 * weylErnstDt a₀ N q r (-1) -
      4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 * weylErnstA a₀ N q r (-1) +
      8 * a₀ * r * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1) = 0
    rw [hAS, hCtS, hDtS]; ring
  exact ⟨hG03_N, hG13_N, hG33_N, hG03_S, hG13_S, hG33_S, hNum33_N, hNum33_S, hVN, hVS⟩


end TruthMines.BlackHoleUniqueness
