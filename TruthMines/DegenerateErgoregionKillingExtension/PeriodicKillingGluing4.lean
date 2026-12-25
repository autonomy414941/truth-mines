module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TruthMines.DegenerateErgoregionKillingExtension.LocalKillingCarleman4
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4

/-!
# Isometry Rigidity, Periodic Killing Flow Gluing, and Compact-Slice `2π`-Period Propagation

Establishes the smooth (`C^∞`, non-analytic) local-to-global gluing machinery for stationary
rotational Killing vector fields and their complete `2π`-periodic flows (Radu `arXiv:2609.23872v3`,
eqs. `(2.55)`–`(2.65)` and Lemma 2.9):

1. **Connected Isometry Rigidity (`isometry_eq_id_on_connected_of_fix_and_jacobian_one4`)**:
   Any `C²` local Lorentzian isometry `Φ : U → Ω` on a connected open domain `U ⊆ ℝ⁴` fixing a
   point `p₀ ∈ U` with `jacobianMat4 Φ p₀ = 1` equals the identity throughout `U`.
2. **Complete Periodic Killing Flow Gluing (`periodic_killing_flow_union4`)**:
   Any effective `2π`-periodic stationary Killing flow `(Z₁, Φ₁)` on `stationaryCylinder4 W₁` and
   `2π`-periodic stationary Killing flow `(Z₂, Φ₂)` on `stationaryCylinder4 W₂` whose generators
   agree on `stationaryCylinder4 (W₁ ∩ W₂)` have identical complete orbits on the overlap and glue
   to an effective `2π`-periodic stationary Killing flow on `stationaryCylinder4 (W₁ ∪ W₂)`.
3. **Compact-Slice `2π`-Periodic Killing Extension (`compact_slice_periodic_killing_extension`)**:
   Given local commuting Killing extensions around every point of a compact spatial slice
   `C_slice ⊆ closure W_orig` agreeing with `Z_orig` on `W_orig`, convex-ball jet uniqueness glues
   them on an open neighborhood `V₀ ⊇ C_slice` without partition of unity, and when the projected
   local flow preserves `C_slice`, period-`2π` propagation via a cutoff stationary flow and
   connected isometry rigidity yields an invariant `2π`-periodic open tube `W_tube ⊇ C_slice` that
   glues with `(W_orig, Z_orig, Φ_orig)` on `W_orig ∪ W_tube`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix Metric Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Differential Gronwall uniqueness and autonomous ODE uniqueness -/

/-- One-dimensional differential Gronwall uniqueness: a nonnegative differentiable function
`e : ℝ → ℝ` on `[0, T]` (`0 ≤ T`) satisfying `e(0) = 0` and `e'(t) ≤ C * e(t)` vanishes on `[0, T]`. -/
lemma gronwall_zero_on_Icc {e de : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (he_nn : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (he_hd : ∀ t ∈ Icc 0 T, HasDerivAt e (de t) t)
    (he_le : ∀ t ∈ Icc 0 T, de t ≤ C * e t)
    (he0 : e 0 = 0) :
    ∀ t ∈ Icc 0 T, e t = 0 := by
  let φ : ℝ → ℝ := fun t => Real.exp (-C * t) * e t
  let dφ : ℝ → ℝ := fun t => (-C * Real.exp (-C * t)) * e t + Real.exp (-C * t) * de t
  have hφ_hd : ∀ t ∈ Icc 0 T, HasDerivAt φ (dφ t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => -C * s) (-C) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-C)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-C * s)) (-C * Real.exp (-C * t)) t :=
      hlin.exp.congr_deriv (mul_comm _ _)
    exact hexp.fun_mul (he_hd t ht)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun t ht =>
      (hφ_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ t ∈ interior (Icc 0 T), deriv φ t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have ht_cc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [(hφ_hd t ht_cc).deriv]
    dsimp only [dφ]
    have hexp_pos : 0 < Real.exp (-C * t) := Real.exp_pos _
    have hle := he_le t ht_cc
    nlinarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont hφ_diff hφ_nonpos
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, hT⟩
  have hle0 : φ t ≤ φ 0 := hanti h0_mem ht ht.1
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [he0, mul_zero]
  rw [hφ0] at hle0
  dsimp only [φ] at hle0
  have hexp_pos : 0 < Real.exp (-C * t) := Real.exp_pos _
  have hnn : 0 ≤ e t := he_nn t ht
  nlinarith

/-- Autonomous `C¹` ODE uniqueness on `[a, b]` in `ι → ℝ` (`[Fintype ι]`): any two curves solving
`γ' = F(γ)` in an open domain `U` with `ContDiffOn ℝ 1 F U` that agree at `t₀ ∈ [a, b]` coincide
throughout `[a, b]`. -/
lemma ode_unique_on_Icc {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U)
    {F : (ι → ℝ) → (ι → ℝ)} (hF : ContDiffOn ℝ 1 F U)
    {γ₁ γ₂ : ℝ → (ι → ℝ)} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ₁_mem : ∀ t ∈ Icc a b, γ₁ t ∈ U)
    (_hγ₂_mem : ∀ t ∈ Icc a b, γ₂ t ∈ U)
    (hγ₁_hd : ∀ t ∈ Icc a b, ∀ i : ι, HasDerivAt (fun s => γ₁ s i) (F (γ₁ t) i) t)
    (hγ₂_hd : ∀ t ∈ Icc a b, ∀ i : ι, HasDerivAt (fun s => γ₂ s i) (F (γ₂ t) i) t)
    (hinit : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  have hγ₁_cont : ContinuousOn γ₁ (Icc a b) :=
    continuousOn_pi.mpr fun i t ht => (hγ₁_hd t ht i).continuousAt.continuousWithinAt
  have hγ₂_cont : ContinuousOn γ₂ (Icc a b) :=
    continuousOn_pi.mpr fun i t ht => (hγ₂_hd t ht i).continuousAt.continuousWithinAt
  have hloc_eq : ∀ s₀ ∈ Icc a b, γ₁ s₀ = γ₂ s₀ →
      ∃ δ > 0, ∀ t ∈ Icc a b, |t - s₀| ≤ δ → γ₁ t = γ₂ t := by
    intro s₀ hs₀ heq₀
    let z₀ : ι → ℝ := γ₁ s₀
    have hz₀ : z₀ ∈ U := hγ₁_mem s₀ hs₀
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    let r : ℝ := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hK_sub : closedBall z₀ r ⊆ U :=
      (closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
    have hK_cpt : IsCompact (closedBall z₀ r) := isCompact_closedBall z₀ r
    have hDF_cont_R : ContinuousOn (fun y => ‖fderiv ℝ F y‖) (ball z₀ R) :=
      ((hF.mono hR_sub).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm
    obtain ⟨y_m, _, hmax_DF⟩ := hK_cpt.exists_isMaxOn
      ⟨z₀, mem_closedBall_self (le_of_lt hr_pos)⟩
      (hDF_cont_R.mono (closedBall_subset_ball (half_lt_self hR_pos)))
    let L : ℝ := ‖fderiv ℝ F y_m‖ + 1
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hLip : ∀ y₁ ∈ closedBall z₀ r, ∀ y₂ ∈ closedBall z₀ r,
        ‖F y₁ - F y₂‖ ≤ L * ‖y₁ - y₂‖ := by
      intro y₁ hy₁ y₂ hy₂
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hF.contDiffAt (hU.mem_nhds (hK_sub hy))).differentiableAt one_ne_zero)
        (fun y hy => ?_) (convex_closedBall z₀ r) hy₂ hy₁
      have hm : ‖fderiv ℝ F y‖ ≤ ‖fderiv ℝ F y_m‖ := hmax_DF hy
      dsimp [L]; linarith
    obtain ⟨δ₁, hδ₁, h1_ball⟩ := Metric.continuousWithinAt_iff.mp (hγ₁_cont s₀ hs₀) r hr_pos
    obtain ⟨δ₂, hδ₂, h2_ball⟩ := Metric.continuousWithinAt_iff.mp (hγ₂_cont s₀ hs₀) r hr_pos
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hin_K : ∀ t ∈ Icc a b, |t - s₀| ≤ δ →
        γ₁ t ∈ closedBall z₀ r ∧ γ₂ t ∈ closedBall z₀ r := by
      intro t ht hdt
      have hd1 : dist t s₀ < δ₁ := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt hdt
          (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _))
      have hd2 : dist t s₀ < δ₂ := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt hdt
          (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _))
      refine ⟨le_of_lt (h1_ball ht hd1), ?_⟩
      have h2 := h2_ball ht hd2
      rw [← heq₀] at h2
      exact le_of_lt h2
    refine ⟨δ, hδ_pos, fun t ht hdt => ?_⟩
    let C_gr : ℝ := 2 * ((Fintype.card ι : ℝ) + 1) * L
    rcases le_total s₀ t with hst | hts
    · let T : ℝ := t - s₀
      have hT_nn : 0 ≤ T := sub_nonneg.mpr hst
      have hsub_t : ∀ τ ∈ Icc 0 T, s₀ + τ ∈ Icc a b ∧ |(s₀ + τ) - s₀| ≤ δ := by
        intro τ hτ
        have habs_t : t - s₀ ≤ δ := by
          have := abs_of_nonneg hT_nn; linarith
        exact ⟨⟨by linarith [hs₀.1, hτ.1], by linarith [ht.2, hτ.2]⟩,
          by rw [add_sub_cancel_left, abs_of_nonneg hτ.1]; linarith [hτ.2]⟩
      let e : ℝ → ℝ := fun τ => ∑ i : ι, (γ₁ (s₀ + τ) i - γ₂ (s₀ + τ) i) ^ 2
      let de : ℝ → ℝ := fun τ =>
        ∑ i : ι, 2 * (γ₁ (s₀ + τ) i - γ₂ (s₀ + τ) i) *
          (F (γ₁ (s₀ + τ)) i - F (γ₂ (s₀ + τ)) i)
      have he_hd : ∀ τ ∈ Icc 0 T, HasDerivAt e (de τ) τ := by
        intro τ hτ
        have hs_ab := (hsub_t τ hτ).1
        have hsh : HasDerivAt (fun u : ℝ => s₀ + u) 1 τ :=
          (hasDerivAt_id' τ).const_add s₀
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hd1 : HasDerivAt (fun u => γ₁ (s₀ + u) i) (F (γ₁ (s₀ + τ)) i) τ := by
          have hc := HasDerivAt.comp τ (hγ₁_hd (s₀ + τ) hs_ab i) hsh
          simpa only [Function.comp_def, mul_one] using hc
        have hd2 : HasDerivAt (fun u => γ₂ (s₀ + u) i) (F (γ₂ (s₀ + τ)) i) τ := by
          have hc := HasDerivAt.comp τ (hγ₂_hd (s₀ + τ) hs_ab i) hsh
          simpa only [Function.comp_def, mul_one] using hc
        have hsub : HasDerivAt (fun u => γ₁ (s₀ + u) i - γ₂ (s₀ + u) i)
            (F (γ₁ (s₀ + τ)) i - F (γ₂ (s₀ + τ)) i) τ := hd1.sub hd2
        simpa only [← sq] using (hsub.fun_mul hsub).congr_deriv (by ring)
      have he_le : ∀ τ ∈ Icc 0 T, de τ ≤ C_gr * e τ := by
        intro τ hτ
        obtain ⟨hs_ab, hs_d⟩ := hsub_t τ hτ
        obtain ⟨h1K, h2K⟩ := hin_K (s₀ + τ) hs_ab hs_d
        let y₁ := γ₁ (s₀ + τ)
        let y₂ := γ₂ (s₀ + τ)
        have hF_lip := hLip y₁ h1K y₂ h2K
        have hnorm_sq : ‖y₁ - y₂‖ ^ 2 ≤ e τ := by
          have h1 : ‖y₁ - y₂‖ ≤ Real.sqrt (e τ) := by
            rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (e τ))]
            intro i
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (f := fun j => (y₁ j - y₂ j) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          calc ‖y₁ - y₂‖ ^ 2 ≤ (Real.sqrt (e τ)) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (y₁ - y₂), Real.sqrt_nonneg (e τ)]) h1
            _ = e τ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hterm : ∀ i : ι,
            2 * (y₁ i - y₂ i) * (F y₁ i - F y₂ i) ≤ 2 * L * e τ := by
          intro i
          have hi1 : |y₁ i - y₂ i| ≤ ‖y₁ - y₂‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) i
          have hi2 : |F y₁ i - F y₂ i| ≤ L * ‖y₁ - y₂‖ :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F y₁ - F y₂) i) hF_lip
          have hprod : (y₁ i - y₂ i) * (F y₁ i - F y₂ i) ≤
              |y₁ i - y₂ i| * |F y₁ i - F y₂ i| := by
            rw [← abs_mul]; exact le_abs_self _
          have hmul : |y₁ i - y₂ i| * |F y₁ i - F y₂ i| ≤ L * ‖y₁ - y₂‖ ^ 2 := by
            calc |y₁ i - y₂ i| * |F y₁ i - F y₂ i|
                ≤ ‖y₁ - y₂‖ * (L * ‖y₁ - y₂‖) :=
                  mul_le_mul hi1 hi2 (abs_nonneg _) (norm_nonneg _)
              _ = L * ‖y₁ - y₂‖ ^ 2 := by ring
          nlinarith [hL_pos]
        calc de τ = ∑ i : ι, 2 * (y₁ i - y₂ i) * (F y₁ i - F y₂ i) := rfl
          _ ≤ ∑ _i : ι, 2 * L * e τ := Finset.sum_le_sum fun i _ => hterm i
          _ = (Fintype.card ι : ℝ) * (2 * L * e τ) := by simp
          _ ≤ C_gr * e τ := by
              dsimp [C_gr]
              have he_nn : 0 ≤ e τ := Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith [hL_pos]
      have he0 : e 0 = 0 := by dsimp [e]; simp [heq₀]
      have heT : e T = 0 := gronwall_zero_on_Icc hT_nn
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        he_hd he_le he0 T ⟨hT_nn, le_refl T⟩
      dsimp only [e] at heT
      ext i
      have hsq0 : (γ₁ (s₀ + T) i - γ₂ (s₀ + T) i) ^ 2 = 0 :=
        le_antisymm
          (le_trans (Finset.single_le_sum
            (f := fun j => (γ₁ (s₀ + T) j - γ₂ (s₀ + T) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            (le_of_eq heT))
          (sq_nonneg _)
      have hT_eq : s₀ + T = t := by dsimp [T]; ring
      rw [hT_eq] at hsq0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · let T : ℝ := s₀ - t
      have hT_nn : 0 ≤ T := sub_nonneg.mpr hts
      have hsub_t : ∀ τ ∈ Icc 0 T, s₀ - τ ∈ Icc a b ∧ |(s₀ - τ) - s₀| ≤ δ := by
        intro τ hτ
        have habs_t : s₀ - t ≤ δ := by
          have : |t - s₀| = s₀ - t := by rw [abs_sub_comm, abs_of_nonneg hT_nn]
          linarith
        exact ⟨⟨by linarith [ht.1, hτ.2], by linarith [hs₀.2, hτ.1]⟩,
          by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hτ.1]; linarith [hτ.2]⟩
      let e : ℝ → ℝ := fun τ => ∑ i : ι, (γ₁ (s₀ - τ) i - γ₂ (s₀ - τ) i) ^ 2
      let de : ℝ → ℝ := fun τ =>
        ∑ i : ι, -2 * (γ₁ (s₀ - τ) i - γ₂ (s₀ - τ) i) *
          (F (γ₁ (s₀ - τ)) i - F (γ₂ (s₀ - τ)) i)
      have he_hd : ∀ τ ∈ Icc 0 T, HasDerivAt e (de τ) τ := by
        intro τ hτ
        have hs_ab := (hsub_t τ hτ).1
        have hsh : HasDerivAt (fun u : ℝ => s₀ - u) (-1) τ := by
          have h0 : HasDerivAt (fun u : ℝ => (-1 : ℝ) * u + s₀) ((-1 : ℝ) * 1) τ :=
            ((hasDerivAt_id τ).const_mul (-1 : ℝ)).add_const s₀
          convert h0 using 1
          · ext u; ring
          · ring
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hd1 : HasDerivAt (fun u => γ₁ (s₀ - u) i) (-F (γ₁ (s₀ - τ)) i) τ := by
          have hc := HasDerivAt.comp τ (hγ₁_hd (s₀ - τ) hs_ab i) hsh
          simpa only [Function.comp_def, mul_neg, mul_one] using hc
        have hd2 : HasDerivAt (fun u => γ₂ (s₀ - u) i) (-F (γ₂ (s₀ - τ)) i) τ := by
          have hc := HasDerivAt.comp τ (hγ₂_hd (s₀ - τ) hs_ab i) hsh
          simpa only [Function.comp_def, mul_neg, mul_one] using hc
        have hsub : HasDerivAt (fun u => γ₁ (s₀ - u) i - γ₂ (s₀ - u) i)
            (-F (γ₁ (s₀ - τ)) i - -F (γ₂ (s₀ - τ)) i) τ := hd1.sub hd2
        simpa only [← sq] using (hsub.fun_mul hsub).congr_deriv (by ring)
      have he_le : ∀ τ ∈ Icc 0 T, de τ ≤ C_gr * e τ := by
        intro τ hτ
        obtain ⟨hs_ab, hs_d⟩ := hsub_t τ hτ
        obtain ⟨h1K, h2K⟩ := hin_K (s₀ - τ) hs_ab hs_d
        let y₁ := γ₁ (s₀ - τ)
        let y₂ := γ₂ (s₀ - τ)
        have hF_lip := hLip y₁ h1K y₂ h2K
        have hnorm_sq : ‖y₁ - y₂‖ ^ 2 ≤ e τ := by
          have h1 : ‖y₁ - y₂‖ ≤ Real.sqrt (e τ) := by
            rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (e τ))]
            intro i
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (f := fun j => (y₁ j - y₂ j) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          calc ‖y₁ - y₂‖ ^ 2 ≤ (Real.sqrt (e τ)) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (y₁ - y₂), Real.sqrt_nonneg (e τ)]) h1
            _ = e τ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hterm : ∀ i : ι,
            -2 * (y₁ i - y₂ i) * (F y₁ i - F y₂ i) ≤ 2 * L * e τ := by
          intro i
          have hi1 : |y₁ i - y₂ i| ≤ ‖y₁ - y₂‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) i
          have hi2 : |F y₁ i - F y₂ i| ≤ L * ‖y₁ - y₂‖ :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F y₁ - F y₂) i) hF_lip
          have hprod : -(y₁ i - y₂ i) * (F y₁ i - F y₂ i) ≤
              |y₁ i - y₂ i| * |F y₁ i - F y₂ i| := by
            have : |-(y₁ i - y₂ i) * (F y₁ i - F y₂ i)| =
                |y₁ i - y₂ i| * |F y₁ i - F y₂ i| := by
              rw [abs_mul, abs_neg]
            linarith [le_abs_self (-(y₁ i - y₂ i) * (F y₁ i - F y₂ i))]
          have hmul : |y₁ i - y₂ i| * |F y₁ i - F y₂ i| ≤ L * ‖y₁ - y₂‖ ^ 2 := by
            calc |y₁ i - y₂ i| * |F y₁ i - F y₂ i|
                ≤ ‖y₁ - y₂‖ * (L * ‖y₁ - y₂‖) :=
                  mul_le_mul hi1 hi2 (abs_nonneg _) (norm_nonneg _)
              _ = L * ‖y₁ - y₂‖ ^ 2 := by ring
          nlinarith [hL_pos]
        calc de τ = ∑ i : ι, -2 * (y₁ i - y₂ i) * (F y₁ i - F y₂ i) := rfl
          _ ≤ ∑ _i : ι, 2 * L * e τ := Finset.sum_le_sum fun i _ => hterm i
          _ = (Fintype.card ι : ℝ) * (2 * L * e τ) := by simp
          _ ≤ C_gr * e τ := by
              dsimp [C_gr]
              have he_nn : 0 ≤ e τ := Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith [hL_pos]
      have he0 : e 0 = 0 := by dsimp [e]; simp [heq₀]
      have heT : e T = 0 := gronwall_zero_on_Icc hT_nn
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        he_hd he_le he0 T ⟨hT_nn, le_refl T⟩
      dsimp only [e] at heT
      ext i
      have hsq0 : (γ₁ (s₀ - T) i - γ₂ (s₀ - T) i) ^ 2 = 0 :=
        le_antisymm
          (le_trans (Finset.single_le_sum
            (f := fun j => (γ₁ (s₀ - T) j - γ₂ (s₀ - T) j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            (le_of_eq heT))
          (sq_nonneg _)
      have hT_eq : s₀ - T = t := by dsimp [T]; ring
      rw [hT_eq] at hsq0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let S_sub : Set (Icc a b) := {s | γ₁ s.1 = γ₂ s.1}
  have hS_open : IsOpen S_sub := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨δ, hδ, hloc⟩ := hloc_eq s.1 s.2 hs
    refine ⟨δ, hδ, fun t ht => ?_⟩
    exact hloc t.1 t.2 (le_of_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using ht))
  have hS_closed : IsClosed S_sub := by
    have hc1 : Continuous (fun s : Icc a b => γ₁ s.1) :=
      hγ₁_cont.comp_continuous continuous_subtype_val fun s => s.2
    have hc2 : Continuous (fun s : Icc a b => γ₂ s.1) :=
      hγ₂_cont.comp_continuous continuous_subtype_val fun s => s.2
    exact isClosed_eq hc1 hc2
  have : ConnectedSpace (Icc a b) :=
    Subtype.connectedSpace ⟨⟨t₀, ht₀⟩, isPreconnected_Icc⟩
  have hS_univ : S_sub = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨t₀, ht₀⟩, hinit⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : Icc a b) ∈ S_sub := by rw [hS_univ]; trivial
  exact hmem

/-! ### 2. Connected Lorentzian isometry rigidity (`(2.55)`) -/

private lemma isometry_pderiv2_eq4
    {g : Sym2Field4} {Ω U : Set Vec4} {Φ : Vec4 → Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hΦ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ x m) U)
    (hΦ_maps : MapsTo Φ U Ω)
    (hΦ_iso : ∀ x ∈ U, pullbackSym2_4 Φ g x = g x)
    {x : Vec4} (hx : x ∈ U) (a b m : Fin 4) :
    pderiv4 a (pderiv4 b (fun z => Φ z m)) x =
      (∑ c : Fin 4, jacobianMat4 Φ x m c * christoffel4 g x c a b) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ x) m p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) := by
  have hΦ_cd_pi : ContDiffOn ℝ 2 Φ U := contDiffOn_pi.mpr hΦ_cd
  have hdet_ne_Ω : ∀ y ∈ Ω, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hg_symm_Ω : ∀ y ∈ Ω, (g y).IsSymm :=
    fun y hy => (hg.lorentzian y hy).symm
  have hg_cd1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g z p q) Ω :=
    fun p q => (hg.smooth p q).of_le (by simp)
  have hdet_pb : (pullbackSym2_4 Φ g x).det ≠ 0 := by
    rw [hΦ_iso x hx]; exact hdet_ne_Ω x (hU_sub hx)
  have hdet_prod :
      (pullbackSym2_4 Φ g x).det =
        (jacobianMat4 Φ x).det * (g (Φ x)).det * (jacobianMat4 Φ x).det := by
    unfold pullbackSym2_4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hJ_ne : (jacobianMat4 Φ x).det ≠ 0 := by
    intro h0; apply hdet_pb; rw [hdet_prod, h0]; ring
  have hJ : IsUnit (jacobianMat4 Φ x).det := isUnit_iff_ne_zero.mpr hJ_ne
  have hG : IsUnit (g (Φ x)).det :=
    isUnit_iff_ne_zero.mpr (hdet_ne_Ω (Φ x) (hΦ_maps hx))
  have hchr_eq : ∀ c : Fin 4,
      christoffel4 (pullbackSym2_4 Φ g) x c a b = christoffel4 g x c a b := by
    intro c
    unfold christoffel4
    rw [hΦ_iso x hx]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hev1 : (fun y => pullbackSym2_4 Φ g y b ρ) =ᶠ[𝓝 x] (fun y => g y b ρ) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact congr_fun (congr_fun (hΦ_iso y hy) b) ρ
    have hev2 : (fun y => pullbackSym2_4 Φ g y a ρ) =ᶠ[𝓝 x] (fun y => g y a ρ) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact congr_fun (congr_fun (hΦ_iso y hy) a) ρ
    have hev3 : (fun y => pullbackSym2_4 Φ g y a b) =ᶠ[𝓝 x] (fun y => g y a b) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact congr_fun (congr_fun (hΦ_iso y hy) a) b
    rw [pderiv4_eq_of_eventuallyEq hev1 a,
        pderiv4_eq_of_eventuallyEq hev2 b,
        pderiv4_eq_of_eventuallyEq hev3 ρ]
  have hpull : ∀ c : Fin 4,
      christoffel4 g x c a b =
        ∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k *
          ((∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
           pderiv4 a (pderiv4 b (fun z => Φ z k)) x) := by
    intro c
    rw [← hchr_eq c]
    exact christoffel4_pullback_on hU_open hg.open_domain hΦ_maps hΦ_cd_pi hg_cd1 hg_symm_Ω
      hx hJ hG c a b
  have hJJinv : ∀ k : Fin 4,
      (∑ c : Fin 4, jacobianMat4 Φ x m c * (jacobianMat4 Φ x)⁻¹ c k) =
        if m = k then 1 else 0 := by
    intro k
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat4 Φ x) hJ) m) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  let Term : Fin 4 → ℝ := fun k =>
    (∑ p : Fin 4, ∑ q : Fin 4,
      christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
    pderiv4 a (pderiv4 b (fun z => Φ z k)) x
  have hsum_c :
      (∑ c : Fin 4, jacobianMat4 Φ x m c * christoffel4 g x c a b) = Term m := by
    simp_rw [hpull]
    change (∑ c : Fin 4, jacobianMat4 Φ x m c *
        ∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * Term k) = Term m
    calc (∑ c : Fin 4, jacobianMat4 Φ x m c *
            ∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * Term k)
        = ∑ k : Fin 4, (∑ c : Fin 4, jacobianMat4 Φ x m c * (jacobianMat4 Φ x)⁻¹ c k) *
            Term k := by
          simp only [Fin.sum_univ_four]; ring
      _ = Term m := by
          simp_rw [hJJinv]; simp
  dsimp only [Term] at hsum_c
  linarith

private def isometryEnergy4 (Φ : Vec4 → Vec4) (x : Vec4) : ℝ :=
  (∑ m : Fin 4, (Φ x m - x m) ^ 2) +
  (∑ m : Fin 4, ∑ b : Fin 4, (jacobianMat4 Φ x m b - (1 : Matrix (Fin 4) (Fin 4) ℝ) m b) ^ 2)

private lemma single_le_triple_fin4_sum (f : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf : ∀ m p q, 0 ≤ f m p q) (m p q : Fin 4) :
    f m p q ≤ ∑ m' : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4, f m' p' q' := by
  have h1 : f m p q ≤ ∑ q' : Fin 4, f m p q' :=
    Finset.single_le_sum (fun q' _ => hf m p q') (Finset.mem_univ q)
  have h2 : (∑ q' : Fin 4, f m p q') ≤ ∑ p' : Fin 4, ∑ q' : Fin 4, f m p' q' :=
    Finset.single_le_sum (f := fun p' => ∑ q' : Fin 4, f m p' q')
      (fun p' _ => Finset.sum_nonneg fun q' _ => hf m p' q') (Finset.mem_univ p)
  have h3 : (∑ p' : Fin 4, ∑ q' : Fin 4, f m p' q') ≤
      ∑ m' : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4, f m' p' q' :=
    Finset.single_le_sum (f := fun m' => ∑ p' : Fin 4, ∑ q' : Fin 4, f m' p' q')
      (fun m' _ => Finset.sum_nonneg fun p' _ => Finset.sum_nonneg fun q' _ => hf m' p' q')
      (Finset.mem_univ m)
  exact h1.trans (h2.trans h3)

private lemma isometry_energy_open_ball_zero4
    {g : Sym2Field4} {Ω U : Set Vec4} {Φ : Vec4 → Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hΦ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ x m) U)
    (hΦ_maps : MapsTo Φ U Ω)
    (hΦ_iso : ∀ x ∈ U, pullbackSym2_4 Φ g x = g x)
    {z : Vec4} (hzU : z ∈ U) (hz_E0 : isometryEnergy4 Φ z = 0) :
    ∃ r > 0, ∀ w ∈ ball z r, w ∈ U ∧ isometryEnergy4 Φ w = 0 := by
  have hΦ_cd_pi : ContDiffOn ℝ 2 Φ U := contDiffOn_pi.mpr hΦ_cd
  have hdet_ne_Ω : ∀ y ∈ Ω, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hJ_cd1 : ∀ m b : Fin 4, ContDiffOn ℝ 1 (fun x => jacobianMat4 Φ x m b) U := by
    intro m b x hx
    unfold jacobianMat4; simp only [Matrix.of_apply]
    exact (contDiffAt_pderiv4 (n := 1) b
      ((hΦ_cd m).contDiffAt (hU_open.mem_nhds hx)) (by norm_num)).contDiffWithinAt
  have hE_nn : ∀ x : Vec4, 0 ≤ isometryEnergy4 Φ x := fun x =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let Δx : Vec4 → Fin 4 → ℝ := fun x m => Φ x m - x m
  let ΔJ : Vec4 → Fin 4 → Fin 4 → ℝ :=
    fun x m b => jacobianMat4 Φ x m b - (1 : Matrix (Fin 4) (Fin 4) ℝ) m b
  have hz_fix : Φ z = z := by
    ext m
    have h0 : (Δx z m) ^ 2 = 0 := le_antisymm
      (le_trans (Finset.single_le_sum (f := fun k => (Δx z k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
        (le_trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (le_of_eq hz_E0)))
      (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hΔJ_z0 : ∀ m b : Fin 4, ΔJ z m b = 0 := fun m b => by
    have h1 : (ΔJ z m b) ^ 2 ≤ ∑ b' : Fin 4, (ΔJ z m b') ^ 2 :=
      Finset.single_le_sum (f := fun b' => (ΔJ z m b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : Fin 4, (ΔJ z m b') ^ 2) ≤
        ∑ m' : Fin 4, ∑ b' : Fin 4, (ΔJ z m' b') ^ 2 :=
      Finset.single_le_sum (f := fun m' => ∑ b' : Fin 4, (ΔJ z m' b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    have h0 : (ΔJ z m b) ^ 2 = 0 := le_antisymm
      ((h1.trans h2).trans ((le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq hz_E0)))
      (sq_nonneg _)
    exact sq_eq_zero_iff.mp h0
  obtain ⟨R₁, hR₁_pos, hR₁_U⟩ := Metric.isOpen_iff.mp hU_open z hzU
  let R₀ : ℝ := R₁ / 3
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have h2R₀_U : closedBall z (2 * R₀) ⊆ U :=
    (closedBall_subset_ball (by dsimp [R₀]; linarith)).trans hR₁_U
  obtain ⟨δ_Φ, hδ_Φ, hΦ_ball⟩ := Metric.continuousAt_iff.mp
    (hΦ_cd_pi.continuousOn.continuousAt (hU_open.mem_nhds hzU))
    (2 * R₀) (by positivity : 0 < 2 * R₀)
  have hex_δJ : ∃ δ_J > 0, ∀ y ∈ ball z δ_J, ∀ m b : Fin 4, |ΔJ y m b| ≤ 1 := by
    have hall : ∀ p : Fin 4 × Fin 4, ∃ δ > 0, ∀ y ∈ ball z δ, |ΔJ y p.1 p.2| ≤ 1 := by
      intro p
      have hcz : ContinuousAt (fun y => ΔJ y p.1 p.2) z :=
        ((hJ_cd1 p.1 p.2).continuousOn.continuousAt (hU_open.mem_nhds hzU)).sub continuousAt_const
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcz 1 zero_lt_one
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h := hb hy
      rw [hΔJ_z0 p.1 p.2, Real.dist_eq, sub_zero] at h
      exact le_of_lt h
    choose δ_p hδ_p hb_p using hall
    let δ_J : ℝ := (Finset.univ : Finset (Fin 4 × Fin 4)).fold min 1 δ_p
    have hδ_J_pos : 0 < δ_J := by
      dsimp [δ_J]; rw [Finset.lt_fold_min]
      exact ⟨zero_lt_one, fun p _ => hδ_p p⟩
    refine ⟨δ_J, hδ_J_pos, fun y hy m b => hb_p (m, b) y ?_⟩
    rw [mem_ball] at hy ⊢
    refine lt_of_lt_of_le hy ?_
    by_contra hlt; push Not at hlt
    have h1 : δ_p (m, b) < δ_J := hlt
    dsimp [δ_J] at h1; rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 (m, b) (Finset.mem_univ _))
  obtain ⟨δ_J, hδ_J, hb_ΔJ⟩ := hex_δJ
  let r : ℝ := min R₀ (min δ_Φ δ_J) / 2
  have hr_pos : 0 < r := half_pos (lt_min hR₀_pos (lt_min hδ_Φ hδ_J))
  have hr_lt_R₀ : r < R₀ :=
    lt_of_lt_of_le (half_lt_self (lt_min hR₀_pos (lt_min hδ_Φ hδ_J))) (min_le_left _ _)
  have hr_lt_δΦ : r < δ_Φ :=
    lt_of_lt_of_le (half_lt_self (lt_min hR₀_pos (lt_min hδ_Φ hδ_J)))
      ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt_δJ : r < δ_J :=
    lt_of_lt_of_le (half_lt_self (lt_min hR₀_pos (lt_min hδ_Φ hδ_J)))
      ((min_le_right _ _).trans (min_le_right _ _))
  let K₂ : Set Vec4 := closedBall z (2 * R₀)
  have hK₂_cpt : IsCompact K₂ := isCompact_closedBall z (2 * R₀)
  have hK₂_Ω : K₂ ⊆ Ω := h2R₀_U.trans hU_sub
  have hΓ_cd : ∀ m p q : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel4 g y m p q) Ω :=
    fun m p q => contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne_Ω m p q
  have hΓ_cd1 : ∀ m p q : Fin 4,
      ContDiffOn ℝ 1 (fun y => christoffel4 g y m p q) Ω :=
    fun m p q => (hΓ_cd m p q).of_le (by simp)
  let Γ_sup_fn : Vec4 → ℝ := fun y =>
    (∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, |christoffel4 g y m p q|) +
    (∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ‖fderiv ℝ (fun w => christoffel4 g w m p q) y‖)
  have hΓ_sup_cont : ContinuousOn Γ_sup_fn Ω := by
    refine (continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun p _ =>
      continuousOn_finsetSum _ fun q _ => ((hΓ_cd1 m p q).continuousOn).abs).add
      (continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun p _ =>
        continuousOn_finsetSum _ fun q _ =>
          ((hΓ_cd1 m p q).continuousOn_fderiv_of_isOpen hg.open_domain le_rfl).norm)
  obtain ⟨y_gm, _, hmax_Γ⟩ := hK₂_cpt.exists_isMaxOn
    ⟨z, mem_closedBall_self (by positivity : 0 ≤ 2 * R₀)⟩
    (hΓ_sup_cont.mono hK₂_Ω)
  let M_Γ : ℝ := Γ_sup_fn y_gm + 1
  have hM_Γ_pos : 0 < M_Γ := by
    have h0 : 0 ≤ Γ_sup_fn y_gm := add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _)
    dsimp [M_Γ]; linarith
  have hΓ_val_le : ∀ y ∈ K₂, ∀ m p q : Fin 4, |christoffel4 g y m p q| ≤ M_Γ := by
    intro y hy m p q
    have h1 := single_le_triple_fin4_sum
      (fun m' p' q' => |christoffel4 g y m' p' q'|) (fun _ _ _ => abs_nonneg _) m p q
    have h2 : Γ_sup_fn y ≤ Γ_sup_fn y_gm := hmax_Γ hy
    have h3 : 0 ≤ ∑ m' : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4,
        ‖fderiv ℝ (fun w => christoffel4 g w m' p' q') y‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [M_Γ, Γ_sup_fn] at h2 ⊢; linarith
  have hΓ_lip : ∀ y₁ ∈ K₂, ∀ y₂ ∈ K₂, ∀ m p q : Fin 4,
      |christoffel4 g y₁ m p q - christoffel4 g y₂ m p q| ≤ M_Γ * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂ m p q
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun w => christoffel4 g w m p q) (C := M_Γ)
      (fun y hy => ((hΓ_cd1 m p q).contDiffAt
        (hg.open_domain.mem_nhds (hK₂_Ω hy))).differentiableAt one_ne_zero)
      (fun y hy => by
        have h1 := single_le_triple_fin4_sum
          (fun m' p' q' => ‖fderiv ℝ (fun w => christoffel4 g w m' p' q') y‖)
          (fun _ _ _ => norm_nonneg _) m p q
        have h2 : Γ_sup_fn y ≤ Γ_sup_fn y_gm := hmax_Γ hy
        have h3 : 0 ≤ ∑ m' : Fin 4, ∑ p' : Fin 4, ∑ q' : Fin 4, |christoffel4 g y m' p' q'| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [M_Γ, Γ_sup_fn] at h2 ⊢; linarith)
      (convex_closedBall z (2 * R₀)) hy₂ hy₁
    simpa [Real.norm_eq_abs] using h
  refine ⟨r, hr_pos, fun w hw => ?_⟩
  have hr_le_2R₀ : r ≤ 2 * R₀ := by linarith [hr_lt_R₀, hR₀_pos]
  have hw_U : w ∈ U :=
    h2R₀_U (closedBall_subset_closedBall hr_le_2R₀ (ball_subset_closedBall hw))
  refine ⟨hw_U, ?_⟩
  let v : Vec4 := w - z
  let γ : ℝ → Vec4 := fun t => z + t • v
  have hγ_r : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall z r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : γ t - z = t • (w - z) := by dsimp [γ, v]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hw_lt : ‖w - z‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hw
    nlinarith [ht.2, norm_nonneg (w - z)]
  have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht =>
    h2R₀_U (closedBall_subset_closedBall hr_le_2R₀ (hγ_r t ht))
  have hγ_K₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K₂ := fun t ht =>
    closedBall_subset_closedBall hr_le_2R₀ (hγ_r t ht)
  have hΦγ_K₂ : ∀ t ∈ Icc (0 : ℝ) 1, Φ (γ t) ∈ K₂ := by
    intro t ht
    have h1 := hΦ_ball (lt_of_le_of_lt (hγ_r t ht) hr_lt_δΦ)
    rw [hz_fix] at h1
    exact le_of_lt h1
  have hΔJ_γ_le1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m b : Fin 4, |ΔJ (γ t) m b| ≤ 1 :=
    fun t ht m b => hb_ΔJ (γ t) (lt_of_le_of_lt (hγ_r t ht) hr_lt_δJ) m b
  have hv_le : ∀ u : Fin 4, |v u| ≤ r := by
    intro u
    have h1 : |v u| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v u
    have h2 : ‖v‖ < r := by simpa [v, dist_eq_norm] using mem_ball.mp hw
    linarith
  have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t := fun t μ => by
    simpa [γ, Pi.add_apply, Pi.smul_apply] using
      ((hasDerivAt_id' t).mul_const (v μ)).const_add (z μ)
  let e_curve : ℝ → ℝ := fun t => isometryEnergy4 Φ (γ t)
  let de_curve : ℝ → ℝ := fun t =>
    (∑ m : Fin 4, 2 * (Δx (γ t) m *
      (∑ u : Fin 4, v u * pderiv4 u (fun y => Δx y m) (γ t)))) +
    (∑ m : Fin 4, ∑ b : Fin 4, 2 * (ΔJ (γ t) m b *
      (∑ u : Fin 4, v u * pderiv4 u (fun y => ΔJ y m b) (γ t))))
  have he_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt e_curve (de_curve t) t := by
    intro t ht
    have hyU := hγ_U t ht
    have hΔx_diff : ∀ m : Fin 4, DifferentiableAt ℝ (fun y => Δx y m) (γ t) := fun m =>
      ((((hΦ_cd m).contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)).differentiableAt
        one_ne_zero).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).differentiableAt
    have hΔJ_diff : ∀ m b : Fin 4, DifferentiableAt ℝ (fun y => ΔJ y m b) (γ t) := fun m b =>
      (((hJ_cd1 m b).contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero).sub
        (differentiableAt_const _)
    change HasDerivAt
      (fun s => (∑ m : Fin 4, (Δx (γ s) m) ^ 2) +
        (∑ m : Fin 4, ∑ b : Fin 4, (ΔJ (γ s) m b) ^ 2)) (de_curve t) t
    refine (HasDerivAt.fun_sum fun m _ => ?_).add
      (HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun b _ => ?_)
    · have hd := hasDerivAt_comp_vec4_curve (hΔx_diff m) (hγ_hd t)
      simpa only [← sq] using (hd.fun_mul hd).congr_deriv (by ring)
    · have hd := hasDerivAt_comp_vec4_curve (hΔJ_diff m b) (hγ_hd t)
      simpa only [← sq] using (hd.fun_mul hd).congr_deriv (by ring)
  let C_lip : ℝ := 200000 * (1 + r) * (1 + M_Γ)
  have he_le : ∀ t ∈ Icc (0 : ℝ) 1, de_curve t ≤ C_lip * e_curve t := by
    intro t ht
    let y := γ t
    have hyU := hγ_U t ht
    have hyK₂ := hγ_K₂ t ht
    have hΦyK₂ := hΦγ_K₂ t ht
    have hp_Δx : ∀ u m : Fin 4, pderiv4 u (fun y' => Δx y' m) y = ΔJ y m u := by
      intro u m
      dsimp [Δx, ΔJ, jacobianMat4]
      have hdΦ : DifferentiableAt ℝ (fun y' => Φ y' m) y :=
        (((hΦ_cd m).contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hdy : DifferentiableAt ℝ (fun y' : Vec4 => y' m) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).differentiableAt
      rw [pderiv4_sub hdΦ hdy u, pderiv4_coord u m y]
      simp [Matrix.one_apply, eq_comm]
    have hp_ΔJ : ∀ u m b : Fin 4,
        |pderiv4 u (fun y' => ΔJ y' m b) y| ≤
          M_Γ * (‖Φ y - y‖ + 52 * ∑ p : Fin 4, ∑ q : Fin 4, |ΔJ y p q|) := by
      intro u m b
      have hdJ : DifferentiableAt ℝ (fun y' => jacobianMat4 Φ y' m b) y :=
        ((hJ_cd1 m b).contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
      have hp_eq : pderiv4 u (fun y' => ΔJ y' m b) y =
          pderiv4 u (pderiv4 b (fun z => Φ z m)) y := by
        dsimp [ΔJ]
        rw [pderiv4_sub hdJ (differentiableAt_const _) u, pderiv4_const, sub_zero]
        rfl
      rw [hp_eq, isometry_pderiv2_eq4 hg hU_open hU_sub hΦ_cd hΦ_maps hΦ_iso hyU u b m]
      have hJ_split : ∀ p q : Fin 4,
          jacobianMat4 Φ y p q = (if p = q then 1 else 0) + ΔJ y p q := by
        intro p q; dsimp [ΔJ]; simp [Matrix.one_apply]
      have hrew :
          (∑ c : Fin 4, jacobianMat4 Φ y m c * christoffel4 g y c u b) -
          (∑ p : Fin 4, ∑ q : Fin 4,
            christoffel4 g (Φ y) m p q * jacobianMat4 Φ y p u * jacobianMat4 Φ y q b) =
          (christoffel4 g y m u b - christoffel4 g (Φ y) m u b) +
          (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b) -
          (∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b) -
          (∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u) -
          (∑ p : Fin 4, ∑ q : Fin 4,
            christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b) := by
        have h_ite_sum : ∀ f : Fin 4 → Fin 4 → ℝ,
            (∑ p : Fin 4, ∑ q : Fin 4, if p = u then f p q else 0) = ∑ q : Fin 4, f u q := by
          intro f; rw [Finset.sum_comm]; simp
        simp_rw [hJ_split]
        simp only [add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, h_ite_sum]
        ring
      rw [hrew]
      have hlip0 : |christoffel4 g y m u b - christoffel4 g (Φ y) m u b| ≤ M_Γ * ‖Φ y - y‖ := by
        rw [abs_sub_comm]
        exact hΓ_lip (Φ y) hΦyK₂ y hyK₂ m u b
      let S_J : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, |ΔJ y p q|
      have hΔ_le_SJ : ∀ p q : Fin 4, |ΔJ y p q| ≤ S_J := fun p q => by
        have h1 : |ΔJ y p q| ≤ ∑ q' : Fin 4, |ΔJ y p q'| :=
          Finset.single_le_sum (f := fun q' => |ΔJ y p q'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
        have h2 : (∑ q' : Fin 4, |ΔJ y p q'|) ≤ S_J :=
          Finset.single_le_sum (f := fun p' => ∑ q' : Fin 4, |ΔJ y p' q'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
        exact h1.trans h2
      have hSJ_nn : 0 ≤ S_J :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs1 : |∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b| ≤ 4 * M_Γ * S_J := by
        calc |∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b|
            ≤ ∑ c : Fin 4, |ΔJ y m c * christoffel4 g y c u b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : Fin 4, M_Γ * S_J := Finset.sum_le_sum fun c _ => by
              rw [abs_mul, mul_comm]
              exact mul_le_mul (hΓ_val_le y hyK₂ c u b) (hΔ_le_SJ m c)
                (abs_nonneg _) (le_of_lt hM_Γ_pos)
          _ = 4 * M_Γ * S_J := by simp; ring
      have hs2 : |∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b| ≤ 4 * M_Γ * S_J := by
        calc |∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b|
            ≤ ∑ q : Fin 4, |christoffel4 g (Φ y) m u q * ΔJ y q b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : Fin 4, M_Γ * S_J := Finset.sum_le_sum fun q _ => by
              rw [abs_mul]
              exact mul_le_mul (hΓ_val_le (Φ y) hΦyK₂ m u q) (hΔ_le_SJ q b)
                (abs_nonneg _) (le_of_lt hM_Γ_pos)
          _ = 4 * M_Γ * S_J := by simp; ring
      have hs3 : |∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u| ≤ 4 * M_Γ * S_J := by
        calc |∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u|
            ≤ ∑ p : Fin 4, |christoffel4 g (Φ y) m p b * ΔJ y p u| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin 4, M_Γ * S_J := Finset.sum_le_sum fun p _ => by
              rw [abs_mul]
              exact mul_le_mul (hΓ_val_le (Φ y) hΦyK₂ m p b) (hΔ_le_SJ p u)
                (abs_nonneg _) (le_of_lt hM_Γ_pos)
          _ = 4 * M_Γ * S_J := by simp; ring
      have hs4 : |∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b| ≤ 16 * M_Γ * S_J := by
        calc |∑ p : Fin 4, ∑ q : Fin 4, christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b|
            ≤ ∑ p : Fin 4, |∑ q : Fin 4, christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : Fin 4, ∑ q : Fin 4, |christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b| :=
              Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin 4, ∑ _q : Fin 4, M_Γ * S_J :=
              Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
                rw [abs_mul, abs_mul]
                have h_a : |christoffel4 g (Φ y) m p q| * |ΔJ y p u| ≤ M_Γ * 1 :=
                  mul_le_mul (hΓ_val_le (Φ y) hΦyK₂ m p q) (hΔJ_γ_le1 t ht p u)
                    (abs_nonneg _) (le_of_lt hM_Γ_pos)
                rw [mul_one] at h_a
                exact mul_le_mul h_a (hΔ_le_SJ q b) (abs_nonneg _) (le_of_lt hM_Γ_pos)
          _ = 16 * M_Γ * S_J := by simp; ring
      have htri :
          |(christoffel4 g y m u b - christoffel4 g (Φ y) m u b) +
            (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b) -
            (∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b) -
            (∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u) -
            (∑ p : Fin 4, ∑ q : Fin 4, christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b)| ≤
          |christoffel4 g y m u b - christoffel4 g (Φ y) m u b| +
          |∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b| +
          |∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b| +
          |∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u| +
          |∑ p : Fin 4, ∑ q : Fin 4, christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b| := by
        have h_a := abs_sub
          ((christoffel4 g y m u b - christoffel4 g (Φ y) m u b) +
            (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b) -
            (∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b) -
            (∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u))
          (∑ p : Fin 4, ∑ q : Fin 4, christoffel4 g (Φ y) m p q * ΔJ y p u * ΔJ y q b)
        have h_b := abs_sub
          ((christoffel4 g y m u b - christoffel4 g (Φ y) m u b) +
            (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b) -
            (∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b))
          (∑ p : Fin 4, christoffel4 g (Φ y) m p b * ΔJ y p u)
        have h_c := abs_sub
          ((christoffel4 g y m u b - christoffel4 g (Φ y) m u b) +
            (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b))
          (∑ q : Fin 4, christoffel4 g (Φ y) m u q * ΔJ y q b)
        have h_d := abs_add_le
          (christoffel4 g y m u b - christoffel4 g (Φ y) m u b)
          (∑ c : Fin 4, ΔJ y m c * christoffel4 g y c u b)
        linarith
      have hSJ_nn : 0 ≤ S_J :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith [hM_Γ_pos]
    have hΔx_abs : ∀ m : Fin 4, |Δx y m| ≤ Real.sqrt (e_curve t) := fun m => by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (le_trans (Finset.single_le_sum (f := fun k => (Δx y k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
          (le_add_of_nonneg_right
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hΔJ_abs : ∀ p q : Fin 4, |ΔJ y p q| ≤ Real.sqrt (e_curve t) := fun p q => by
      rw [← Real.sqrt_sq_eq_abs]
      have h1 : (ΔJ y p q) ^ 2 ≤ ∑ q' : Fin 4, (ΔJ y p q') ^ 2 :=
        Finset.single_le_sum (f := fun q' => (ΔJ y p q') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
      have h2 : (∑ q' : Fin 4, (ΔJ y p q') ^ 2) ≤
          ∑ p' : Fin 4, ∑ q' : Fin 4, (ΔJ y p' q') ^ 2 :=
        Finset.single_le_sum (f := fun p' => ∑ q' : Fin 4, (ΔJ y p' q') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
      exact Real.sqrt_le_sqrt
        ((h1.trans h2).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hnorm_Φ : ‖Φ y - y‖ ≤ Real.sqrt (e_curve t) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro m; simpa [Real.norm_eq_abs, Δx] using hΔx_abs m
    have hSJ_le : (∑ p : Fin 4, ∑ q : Fin 4, |ΔJ y p q|) ≤ 16 * Real.sqrt (e_curve t) := by
      calc (∑ p : Fin 4, ∑ q : Fin 4, |ΔJ y p q|)
          ≤ ∑ _p : Fin 4, ∑ _q : Fin 4, Real.sqrt (e_curve t) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hΔJ_abs p q
        _ = 16 * Real.sqrt (e_curve t) := by simp; ring
    have hsq_e : Real.sqrt (e_curve t) * Real.sqrt (e_curve t) = e_curve t :=
      Real.mul_self_sqrt (hE_nn y)
    have hpart1 :
        (∑ m : Fin 4, 2 * (Δx y m * (∑ u : Fin 4, v u * pderiv4 u (fun y' => Δx y' m) y))) ≤
          32 * r * e_curve t := by
      calc (∑ m : Fin 4, 2 * (Δx y m * (∑ u : Fin 4, v u * pderiv4 u (fun y' => Δx y' m) y)))
          ≤ ∑ _m : Fin 4, 8 * r * e_curve t := Finset.sum_le_sum fun m _ => by
            simp_rw [hp_Δx]
            rw [Finset.mul_sum, Finset.mul_sum]
            calc (∑ u : Fin 4, 2 * (Δx y m * (v u * ΔJ y m u)))
                ≤ ∑ _u : Fin 4, 2 * r * e_curve t := Finset.sum_le_sum fun u _ => by
                  have h1 : 2 * (Δx y m * (v u * ΔJ y m u)) ≤
                      2 * |v u| * (|Δx y m| * |ΔJ y m u|) := by
                    have : |2 * (Δx y m * (v u * ΔJ y m u))| =
                        2 * |v u| * (|Δx y m| * |ΔJ y m u|) := by
                      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                      ring
                    linarith [le_abs_self (2 * (Δx y m * (v u * ΔJ y m u)))]
                  have h2 : |Δx y m| * |ΔJ y m u| ≤ e_curve t := by
                    calc |Δx y m| * |ΔJ y m u|
                        ≤ Real.sqrt (e_curve t) * Real.sqrt (e_curve t) :=
                          mul_le_mul (hΔx_abs m) (hΔJ_abs m u) (abs_nonneg _)
                            (Real.sqrt_nonneg _)
                      _ = e_curve t := hsq_e
                  nlinarith [hv_le u, abs_nonneg (v u), hE_nn y]
              _ = 8 * r * e_curve t := by simp; ring
        _ = 32 * r * e_curve t := by simp; ring
    have hpart2 :
        (∑ m : Fin 4, ∑ b : Fin 4, 2 * (ΔJ y m b *
          (∑ u : Fin 4, v u * pderiv4 u (fun y' => ΔJ y' m b) y))) ≤
        112000 * r * M_Γ * e_curve t := by
      have hrM_nn : 0 ≤ r * M_Γ := mul_nonneg (le_of_lt hr_pos) (le_of_lt hM_Γ_pos)
      calc (∑ m : Fin 4, ∑ b : Fin 4, 2 * (ΔJ y m b *
            (∑ u : Fin 4, v u * pderiv4 u (fun y' => ΔJ y' m b) y)))
          ≤ ∑ _m : Fin 4, ∑ _b : Fin 4, 7000 * (r * M_Γ) * e_curve t :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun b _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
              calc (∑ u : Fin 4, 2 * (ΔJ y m b * (v u * pderiv4 u (fun y' => ΔJ y' m b) y)))
                  ≤ ∑ _u : Fin 4, 1750 * (r * M_Γ) * e_curve t := Finset.sum_le_sum fun u _ => by
                    have hp_le : |pderiv4 u (fun y' => ΔJ y' m b) y| ≤
                        833 * M_Γ * Real.sqrt (e_curve t) := by
                      nlinarith [hp_ΔJ u m b, hnorm_Φ, hSJ_le, hM_Γ_pos]
                    have h1 : 2 * (ΔJ y m b * (v u * pderiv4 u (fun y' => ΔJ y' m b) y)) ≤
                        (2 * |v u|) * (|ΔJ y m b| * |pderiv4 u (fun y' => ΔJ y' m b) y|) := by
                      have : |2 * (ΔJ y m b * (v u * pderiv4 u (fun y' => ΔJ y' m b) y))| =
                          (2 * |v u|) * (|ΔJ y m b| * |pderiv4 u (fun y' => ΔJ y' m b) y|) := by
                        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                        ring
                      linarith [le_abs_self (2 * (ΔJ y m b * (v u * pderiv4 u (fun y' => ΔJ y' m b) y)))]
                    have h2 : |ΔJ y m b| * |pderiv4 u (fun y' => ΔJ y' m b) y| ≤
                        833 * M_Γ * e_curve t := by
                      calc |ΔJ y m b| * |pderiv4 u (fun y' => ΔJ y' m b) y|
                          ≤ Real.sqrt (e_curve t) * (833 * M_Γ * Real.sqrt (e_curve t)) :=
                            mul_le_mul (hΔJ_abs m b) hp_le (abs_nonneg _) (Real.sqrt_nonneg _)
                        _ = 833 * M_Γ * (Real.sqrt (e_curve t) * Real.sqrt (e_curve t)) := by ring
                        _ = 833 * M_Γ * e_curve t := by rw [hsq_e]
                    have h3 : (2 * |v u|) * (|ΔJ y m b| * |pderiv4 u (fun y' => ΔJ y' m b) y|) ≤
                        (2 * r) * (833 * M_Γ * e_curve t) :=
                      mul_le_mul (by linarith [hv_le u]) h2
                        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith [hr_pos])
                    have h4 : (2 * r) * (833 * M_Γ * e_curve t) =
                        1666 * (r * M_Γ) * e_curve t := by ring
                    rw [h4] at h3
                    nlinarith [h1, h3, hrM_nn, hE_nn y]
                _ = 7000 * (r * M_Γ) * e_curve t := by simp; ring
        _ = 112000 * r * M_Γ * e_curve t := by simp; ring
    have hC_ge : 32 * r + 112000 * r * M_Γ ≤ C_lip := by
      dsimp [C_lip]
      nlinarith [hr_pos, hM_Γ_pos, mul_nonneg (le_of_lt hr_pos) (le_of_lt hM_Γ_pos)]
    have hsum_le : de_curve t ≤ (32 * r + 112000 * r * M_Γ) * e_curve t := by
      dsimp only [de_curve]
      linarith [hpart1, hpart2]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hC_ge (hE_nn y))
  have he0 : e_curve 0 = 0 := by
    dsimp [e_curve, γ]; rw [zero_smul, add_zero]; exact hz_E0
  have he1 : e_curve 1 = 0 := gronwall_zero_on_Icc zero_le_one
    (fun t _ => hE_nn (γ t)) he_hd he_le he0 1 ⟨zero_le_one, le_refl 1⟩
  have hγ1 : γ 1 = w := by dsimp [γ, v]; rw [one_smul, add_sub_cancel]
  simpa [e_curve, hγ1] using he1

/-- **Connected Lorentzian Isometry Rigidity** (Radu `arXiv:2609.23872v3`, eq. `(2.55)`):
if `Φ : ℝ⁴ → ℝ⁴` is a `C²` map on a preconnected open set `U ⊆ Ω` mapping `U` into `Ω` with
`Φ^* g = g` on `U`, and if `Φ(p₀) = p₀` and `DΦ(p₀) = Id` at some `p₀ ∈ U`, then `Φ = Id` on `U`. -/
theorem isometry_eq_id_on_connected_of_fix_and_jacobian_one4
    {g : Sym2Field4} {Ω U : Set Vec4} {Φ : Vec4 → Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω)
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ Ω)
    (hΦ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ x m) U)
    (hΦ_maps : MapsTo Φ U Ω)
    (hΦ_iso : ∀ x ∈ U, pullbackSym2_4 Φ g x = g x)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U)
    (hfix₀ : Φ p₀ = p₀) (hjac₀ : jacobianMat4 Φ p₀ = 1) :
    ∀ x ∈ U, Φ x = x := by
  have hJ_cd1 : ∀ m b : Fin 4, ContDiffOn ℝ 1 (fun x => jacobianMat4 Φ x m b) U := by
    intro m b x hx
    unfold jacobianMat4; simp only [Matrix.of_apply]
    exact (contDiffAt_pderiv4 (n := 1) b
      ((hΦ_cd m).contDiffAt (hU_open.mem_nhds hx)) (by norm_num)).contDiffWithinAt
  have hE_cont : ContinuousOn (isometryEnergy4 Φ) U := by
    unfold isometryEnergy4
    refine (continuousOn_finsetSum _ fun m _ => ?_).add
      (continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun b _ => ?_)
    · exact (((hΦ_cd m).continuousOn).sub (continuous_apply m).continuousOn).pow 2
    · exact (((hJ_cd1 m b).continuousOn).sub continuousOn_const).pow 2
  have hp₀_E0 : isometryEnergy4 Φ p₀ = 0 := by
    unfold isometryEnergy4; simp [hfix₀, hjac₀]
  let A : Set Vec4 := {x ∈ U | isometryEnergy4 Φ x = 0}
  let B : Set Vec4 := {x ∈ U | isometryEnergy4 Φ x ≠ 0}
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r₁, hr₁, hsub1⟩ := Metric.isOpen_iff.mp hU_open z hz.1
    have hc_at : ContinuousAt (isometryEnergy4 Φ) z :=
      hE_cont.continuousAt (hU_open.mem_nhds hz.1)
    obtain ⟨r₂, hr₂, hne2⟩ := Metric.eventually_nhds_iff.mp (hc_at.eventually_ne hz.2)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
    exact ⟨hsub1 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))),
      hne2 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z hz
    exact isometry_energy_open_ball_zero4 hg hU_open hU_sub hΦ_cd hΦ_maps hΦ_iso hz.1 hz.2
  have hB_empty : B = ∅ := by
    by_contra hne
    obtain ⟨x_b, hx_b⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hcov : U ⊆ A ∪ B := fun x hx => by
      by_cases h0 : isometryEnergy4 Φ x = 0
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h0⟩
    obtain ⟨x_ab, _, hxA, hxB⟩ := hU_conn A B hA_open hB_open hcov
      ⟨p₀, hp₀, hp₀, hp₀_E0⟩ ⟨x_b, hx_b.1, hx_b⟩
    exact hxB.2 hxA.2
  intro x hx
  have hxA : x ∈ A := by
    by_contra hnotA
    have hxB : x ∈ B := ⟨hx, fun h0 => hnotA ⟨hx, h0⟩⟩
    rw [hB_empty] at hxB
    exact hxB
  ext m
  have h0 : (Φ x m - x m) ^ 2 = 0 := le_antisymm
    (le_trans (Finset.single_le_sum (f := fun k => (Φ x k - x k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
      (le_trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (le_of_eq hxA.2)))
    (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-! ### 3. Complete `2π`-periodic Killing flow gluing (`(2.56)`) -/

/-- Complete `2π`-periodic stationary Killing flow `Φ : ℝ → ℝ⁴ → ℝ⁴` generated by `Z` on `U`
(without the global effectiveness side-condition `effective_period`, which propagates automatically
from an effective sub-domain upon gluing). -/
structure IsPeriodicKillingFlow4
    (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) (g : Sym2Field4) (U : Set Vec4) : Prop where
  killing : IsKillingField4 Z g U
  commutes_stationary : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0
  flow_smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (Set.univ ×ˢ U)
  flow_maps : ∀ θ : ℝ, ∀ x ∈ U, Φ θ x ∈ U
  flow_zero : ∀ x ∈ U, Φ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, Φ (θ₁ + θ₂) x = Φ θ₁ (Φ θ₂ x)
  flow_stationary : ∀ θ s : ℝ, ∀ x ∈ U, Φ θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ θ x)
  flow_generator : ∀ x ∈ U, ∀ μ : Fin 4, deriv (fun θ => Φ θ x μ) 0 = Z x μ
  flow_period : ∀ x ∈ U, Φ (2 * Real.pi) x = x

lemma IsEffectivePeriodicKillingFlow4.toIsPeriodicKillingFlow4
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (h : IsEffectivePeriodicKillingFlow4 Z Φ g U) :
    IsPeriodicKillingFlow4 Z Φ g U where
  killing := h.killing
  commutes_stationary := h.commutes_stationary
  flow_smooth := h.flow_smooth
  flow_maps := h.flow_maps
  flow_zero := h.flow_zero
  flow_add := h.flow_add
  flow_stationary := h.flow_stationary
  flow_generator := h.flow_generator
  flow_period := h.flow_period

lemma IsPeriodicKillingFlow4.hasDerivAt_flow
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (h : IsPeriodicKillingFlow4 Z Φ g U)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => Φ s x μ) (Z (Φ θ x) μ) θ := by
  let y : Vec4 := Φ θ x
  have hy : y ∈ U := h.flow_maps θ x hx
  have hopen_prod : IsOpen (Set.univ ×ˢ U : Set (ℝ × Vec4)) := isOpen_univ.prod hU
  have hp_mem : ((0 : ℝ), y) ∈ (Set.univ ×ˢ U : Set (ℝ × Vec4)) := ⟨trivial, hy⟩
  have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (0, y) :=
    (h.flow_smooth μ).contDiffAt (hopen_prod.mem_nhds hp_mem)
  have hcd_0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => Φ τ y μ) 0 :=
    hcd_at.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_0 : DifferentiableAt ℝ (fun τ : ℝ => Φ τ y μ) 0 :=
    (hcd_0.of_le (by simp)).differentiableAt one_ne_zero
  have hhd_0 : HasDerivAt (fun τ : ℝ => Φ τ y μ) (Z y μ) 0 := by
    rw [← h.flow_generator y hy μ]
    exact hdiff_0.hasDerivAt
  let g_sub : ℝ → ℝ := fun s : ℝ => s - θ
  have hsub : HasDerivAt g_sub 1 θ := by
    have h0 : HasDerivAt (fun s : ℝ => (1 : ℝ) * s + (-θ)) ((1 : ℝ) * 1) θ :=
      ((hasDerivAt_id θ).const_mul (1 : ℝ)).add_const (-θ)
    convert h0 using 1
    · ext s; dsimp [g_sub]; ring
    · ring
  have hhd_0' : HasDerivAt (fun τ : ℝ => Φ τ y μ) (Z y μ) (g_sub θ) := by
    dsimp [g_sub]; rw [sub_self]; exact hhd_0
  have hcomp := HasDerivAt.comp θ hhd_0' hsub
  have hfun_eq : ((fun τ : ℝ => Φ τ y μ) ∘ g_sub) = (fun s : ℝ => Φ s x μ) := by
    ext s
    dsimp [Function.comp_def, g_sub, y]
    rw [← h.flow_add (s - θ) θ x hx, sub_add_cancel]
  rw [hfun_eq, mul_one] at hcomp
  exact hcomp

/-- Complete periodic Killing flows whose generators agree on the intersection of two open domains
have identical orbits on the intersection (Radu `arXiv:2609.23872v3`, eq. `(2.56)`). -/
lemma periodic_killing_flow_eq_on_inter4
    {Z₁ Z₂ : VecField4} {Φ₁ Φ₂ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U₁ U₂ : Set Vec4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : IsPeriodicKillingFlow4 Z₁ Φ₁ g U₁)
    (h₂ : IsPeriodicKillingFlow4 Z₂ Φ₂ g U₂)
    (hagree : ∀ x ∈ U₁ ∩ U₂, Z₁ x = Z₂ x) :
    ∀ x ∈ U₁ ∩ U₂, ∀ θ : ℝ, Φ₁ θ x = Φ₂ θ x ∧ Φ₁ θ x ∈ U₁ ∩ U₂ := by
  have hU₁₂ : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hZ₁_cd1 : ContDiffOn ℝ 1 Z₁ (U₁ ∩ U₂) :=
    contDiffOn_pi.mpr fun μ => ((h₁.killing.smooth μ).mono inter_subset_left).of_le (by simp)
  -- First prove forward equality on `[0, T]` for every `T ≥ 0`
  have h_nonneg : ∀ x ∈ U₁ ∩ U₂, ∀ T : ℝ, 0 ≤ T →
      ∀ t ∈ Icc 0 T, Φ₁ t x = Φ₂ t x ∧ Φ₁ t x ∈ U₁ ∩ U₂ := by
    intro x hx T hT
    have hcont₁ : Continuous (fun s : ℝ => Φ₁ s x) :=
      continuous_pi fun μ => continuous_iff_continuousAt.mpr fun s =>
        (h₁.hasDerivAt_flow hU₁ hx.1 s μ).continuousAt
    have hcont₂ : Continuous (fun s : ℝ => Φ₂ s x) :=
      continuous_pi fun μ => continuous_iff_continuousAt.mpr fun s =>
        (h₂.hasDerivAt_flow hU₂ hx.2 s μ).continuousAt
    let A : Set ℝ :=
      {b ∈ Icc 0 T | ∀ t ∈ Icc 0 b, Φ₁ t x = Φ₂ t x ∧ Φ₁ t x ∈ U₁ ∩ U₂}
    have h0A : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_refl 0, hT⟩, fun t ht => ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [h₁.flow_zero x hx.1, h₂.flow_zero x hx.2]
      exact ⟨rfl, hx⟩
    have hA_bdd : BddAbove A := ⟨T, fun _ hb => hb.1.2⟩
    let b : ℝ := sSup A
    have hb_ge0 : 0 ≤ b := le_csSup hA_bdd h0A
    have hb_leT : b ≤ T := csSup_le ⟨0, h0A⟩ fun _ hb' => hb'.1.2
    have h_lt_b : ∀ t : ℝ, 0 ≤ t → t < b → Φ₁ t x = Φ₂ t x ∧ Φ₁ t x ∈ U₁ ∩ U₂ := by
      intro t ht0 htb
      obtain ⟨b', hb'A, htb'⟩ := (lt_csSup_iff hA_bdd ⟨0, h0A⟩).mp htb
      exact hb'A.2 t ⟨ht0, le_of_lt htb'⟩
    have hb_eq : Φ₁ b x = Φ₂ b x := by
      rcases eq_or_lt_of_le hb_ge0 with hb0 | hb_pos
      · rw [← hb0, h₁.flow_zero x hx.1, h₂.flow_zero x hx.2]
      · have hne : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot' ⟨0, hb_pos⟩ le_rfl
        have ht1 : Tendsto (fun s : ℝ => Φ₁ s x) (𝓝[<] b) (𝓝 (Φ₁ b x)) :=
          hcont₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun s : ℝ => Φ₂ s x) (𝓝[<] b) (𝓝 (Φ₂ b x)) :=
          hcont₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun s : ℝ => Φ₁ s x) =ᶠ[𝓝[<] b] (fun s : ℝ => Φ₂ s x) := by
          filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs
          exact (h_lt_b s (le_of_lt hs.1) hs.2).1
        exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    have hb_mem_U : Φ₁ b x ∈ U₁ ∩ U₂ := by
      refine ⟨h₁.flow_maps b x hx.1, ?_⟩
      rw [hb_eq]; exact h₂.flow_maps b x hx.2
    have hb_in_A : b ∈ A := by
      refine ⟨⟨hb_ge0, hb_leT⟩, fun t ht => ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact ⟨hb_eq, hb_mem_U⟩
      · exact h_lt_b t ht.1 hlt
    have hb_eq_T : b = T := by
      by_contra hne_T
      have hb_lt_T : b < T := lt_of_le_of_ne hb_leT hne_T
      have hopen1 : IsOpen ((fun s : ℝ => Φ₁ s x) ⁻¹' (U₁ ∩ U₂)) := hU₁₂.preimage hcont₁
      have hopen2 : IsOpen ((fun s : ℝ => Φ₂ s x) ⁻¹' (U₁ ∩ U₂)) := hU₁₂.preimage hcont₂
      have hb_pre2 : b ∈ (fun s : ℝ => Φ₂ s x) ⁻¹' (U₁ ∩ U₂) := by
        change Φ₂ b x ∈ U₁ ∩ U₂; rw [← hb_eq]; exact hb_mem_U
      obtain ⟨δ₁, hδ₁, hsub1⟩ := Metric.isOpen_iff.mp hopen1 b hb_mem_U
      obtain ⟨δ₂, hδ₂, hsub2⟩ := Metric.isOpen_iff.mp hopen2 b hb_pre2
      let δ : ℝ := min (T - b) (min δ₁ δ₂ / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hb_lt_T) (half_pos (lt_min hδ₁ hδ₂))
      have hbd_le_T : b + δ ≤ T := by
        have : δ ≤ T - b := min_le_left _ _; linarith
      have h1_in : ∀ s ∈ Icc b (b + δ), Φ₁ s x ∈ U₁ ∩ U₂ := by
        intro s hs
        apply hsub1
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : δ ≤ min δ₁ δ₂ / 2 := min_le_right _ _
        have : min δ₁ δ₂ / 2 < δ₁ :=
          lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
        linarith [hs.2]
      have h2_in : ∀ s ∈ Icc b (b + δ), Φ₂ s x ∈ U₁ ∩ U₂ := by
        intro s hs
        apply hsub2
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : δ ≤ min δ₁ δ₂ / 2 := min_le_right _ _
        have : min δ₁ δ₂ / 2 < δ₂ :=
          lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
        linarith [hs.2]
      have hode_eq : ∀ s ∈ Icc b (b + δ), Φ₁ s x = Φ₂ s x :=
        ode_unique_on_Icc hU₁₂ hZ₁_cd1 ⟨le_refl b, by linarith⟩ h1_in h2_in
          (fun s hs μ => h₁.hasDerivAt_flow hU₁ hx.1 s μ)
          (fun s hs μ => by
            rw [hagree (Φ₂ s x) (h2_in s hs)]
            exact h₂.hasDerivAt_flow hU₂ hx.2 s μ)
          hb_eq
      have hbd_A : b + δ ∈ A := by
        refine ⟨⟨by linarith, hbd_le_T⟩, fun t ht => ?_⟩
        rcases le_total t b with htb | hbt
        · exact hb_in_A.2 t ⟨ht.1, htb⟩
        · exact ⟨hode_eq t ⟨hbt, ht.2⟩, h1_in t ⟨hbt, ht.2⟩⟩
      have hle_b : b + δ ≤ b := le_csSup hA_bdd hbd_A
      linarith
    rw [← hb_eq_T]
    exact hb_in_A.2
  -- Extend to all `θ ∈ ℝ` via `2π`-periodicity
  have hper_nat : ∀ {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4},
      IsPeriodicKillingFlow4 Z Φ g U →
      ∀ y ∈ U, ∀ (m : ℕ) (θ : ℝ), Φ (θ + (m : ℝ) * (2 * Real.pi)) y = Φ θ y := by
    intro Z Φ U h y hy m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have hrew : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hrew, h.flow_add _ (2 * Real.pi) y hy, h.flow_period y hy, ih θ]
  intro x hx θ
  obtain ⟨m, hm⟩ := exists_nat_gt (-θ / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpos : 0 ≤ θ + (m : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ h2pi).mp hm; linarith
  let T : ℝ := θ + (m : ℝ) * (2 * Real.pi)
  have hT := h_nonneg x hx T hpos T ⟨hpos, le_refl T⟩
  dsimp only [T] at hT
  rw [hper_nat h₁ x hx.1 m θ, hper_nat h₂ x hx.2 m θ] at hT
  exact hT

/-- **Gluing of Complete `2π`-Periodic Stationary Killing Flows**
(Radu `arXiv:2609.23872v3`, eq. `(2.56)`):
given an effective `2π`-periodic stationary Killing flow `(Z₁, Φ₁)` on `stationaryCylinder4 W₁`
and a `2π`-periodic stationary Killing flow `(Z₂, Φ₂)` on `stationaryCylinder4 W₂` whose Killing
generators agree on `stationaryCylinder4 (W₁ ∩ W₂)`, there exists a smooth effective `2π`-periodic
stationary Killing flow `(Z, Φ)` on `stationaryCylinder4 (W₁ ∪ W₂)` agreeing with `(Z₁, Φ₁)` on
`stationaryCylinder4 W₁` and with `(Z₂, Φ₂)` on `stationaryCylinder4 W₂`. -/
theorem periodic_killing_flow_union4
    {W₁ W₂ : Set Vec3} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    {Z₁ Z₂ : VecField4} {Φ₁ Φ₂ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (h₁ : IsEffectivePeriodicKillingFlow4 Z₁ Φ₁ g (stationaryCylinder4 W₁))
    (h₂ : IsPeriodicKillingFlow4 Z₂ Φ₂ g (stationaryCylinder4 W₂))
    (hagree : ∀ x ∈ stationaryCylinder4 (W₁ ∩ W₂), Z₁ x = Z₂ x) :
    ∃ (Z : VecField4) (Φ : ℝ → Vec4 → Vec4),
      IsEffectivePeriodicKillingFlow4 Z Φ g (stationaryCylinder4 (W₁ ∪ W₂)) ∧
      (∀ x ∈ stationaryCylinder4 W₁, Z x = Z₁ x ∧ ∀ θ : ℝ, Φ θ x = Φ₁ θ x) ∧
      (∀ x ∈ stationaryCylinder4 W₂, Z x = Z₂ x ∧ ∀ θ : ℝ, Φ θ x = Φ₂ θ x) := by
  let U₁ : Set Vec4 := stationaryCylinder4 W₁
  let U₂ : Set Vec4 := stationaryCylinder4 W₂
  let U : Set Vec4 := stationaryCylinder4 (W₁ ∪ W₂)
  have hU₁_open : IsOpen U₁ := isOpen_stationaryCylinder4 hW₁
  have hU₂_open : IsOpen U₂ := isOpen_stationaryCylinder4 hW₂
  have hU_eq : U = U₁ ∪ U₂ := rfl
  have hinter_eq : U₁ ∩ U₂ = stationaryCylinder4 (W₁ ∩ W₂) := rfl
  have hflow_inter :=
    periodic_killing_flow_eq_on_inter4 hU₁_open hU₂_open
      h₁.toIsPeriodicKillingFlow4 h₂ (by simpa only [hinter_eq] using hagree)
  classical
  let Z : VecField4 := fun x => if x ∈ U₁ then Z₁ x else Z₂ x
  let Φ : ℝ → Vec4 → Vec4 := fun θ x => if x ∈ U₁ then Φ₁ θ x else Φ₂ θ x
  have hZ_on_1 : ∀ x ∈ U₁, Z x = Z₁ x := fun x hx => by
    dsimp [Z]; split_ifs; rfl
  have hZ_on_2 : ∀ x ∈ U₂, Z x = Z₂ x := fun x hx => by
    dsimp [Z]
    split_ifs with hx₁
    · exact hagree x ⟨hx₁, hx⟩
    · rfl
  have hΦ_on_1 : ∀ θ : ℝ, ∀ x ∈ U₁, Φ θ x = Φ₁ θ x := fun _ x hx => by
    dsimp [Φ]; split_ifs; rfl
  have hΦ_on_2 : ∀ θ : ℝ, ∀ x ∈ U₂, Φ θ x = Φ₂ θ x := fun θ x hx => by
    dsimp [Φ]
    split_ifs with hx₁
    · exact (hflow_inter x ⟨hx₁, hx⟩ θ).1
    · rfl
  have hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x μ) U := by
    intro μ x hx
    rcases hx with hx₁ | hx₂
    · have hev : (fun y => Z y μ) =ᶠ[𝓝 x] (fun y => Z₁ y μ) := by
        filter_upwards [hU₁_open.mem_nhds hx₁] with y hy
        rw [hZ_on_1 y hy]
      exact (((h₁.killing.smooth μ).contDiffAt (hU₁_open.mem_nhds hx₁)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : (fun y => Z y μ) =ᶠ[𝓝 x] (fun y => Z₂ y μ) := by
        filter_upwards [hU₂_open.mem_nhds hx₂] with y hy
        rw [hZ_on_2 y hy]
      exact (((h₂.killing.smooth μ).contDiffAt (hU₂_open.mem_nhds hx₂)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hZ_kill : ∀ x ∈ U, ∀ μ ν : Fin 4, lieDerivMetric4 Z g x μ ν = 0 := by
    intro x hx μ ν
    rcases hx with hx₁ | hx₂
    · have hev : ∀ ρ : Fin 4, (fun y => Z y ρ) =ᶠ[𝓝 x] (fun y => Z₁ y ρ) := fun ρ => by
        filter_upwards [hU₁_open.mem_nhds hx₁] with y hy; rw [hZ_on_1 y hy]
      unfold lieDerivMetric4
      rw [hZ_on_1 x hx₁]
      simp_rw [pderiv4_eq_of_eventuallyEq (hev _) μ, pderiv4_eq_of_eventuallyEq (hev _) ν]
      exact h₁.killing.killing x hx₁ μ ν
    · have hev : ∀ ρ : Fin 4, (fun y => Z y ρ) =ᶠ[𝓝 x] (fun y => Z₂ y ρ) := fun ρ => by
        filter_upwards [hU₂_open.mem_nhds hx₂] with y hy; rw [hZ_on_2 y hy]
      unfold lieDerivMetric4
      rw [hZ_on_2 x hx₂]
      simp_rw [pderiv4_eq_of_eventuallyEq (hev _) μ, pderiv4_eq_of_eventuallyEq (hev _) ν]
      exact h₂.killing.killing x hx₂ μ ν
  have hZ_comm : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0 := by
    intro x hx
    rcases hx with hx₁ | hx₂
    · have hev : ∀ ρ : Fin 4, (fun y => Z y ρ) =ᶠ[𝓝 x] (fun y => Z₁ y ρ) := fun ρ => by
        filter_upwards [hU₁_open.mem_nhds hx₁] with y hy; rw [hZ_on_1 y hy]
      ext σ; unfold lieBracket4
      rw [hZ_on_1 x hx₁]
      have hcongr : ∀ μ : Fin 4, pderiv4 μ (fun y => Z y σ) x = pderiv4 μ (fun y => Z₁ y σ) x :=
        fun μ => pderiv4_eq_of_eventuallyEq (hev σ) μ
      simp_rw [hcongr]
      exact congr_fun (h₁.commutes_stationary x hx₁) σ
    · have hev : ∀ ρ : Fin 4, (fun y => Z y ρ) =ᶠ[𝓝 x] (fun y => Z₂ y ρ) := fun ρ => by
        filter_upwards [hU₂_open.mem_nhds hx₂] with y hy; rw [hZ_on_2 y hy]
      ext σ; unfold lieBracket4
      rw [hZ_on_2 x hx₂]
      have hcongr : ∀ μ : Fin 4, pderiv4 μ (fun y => Z y σ) x = pderiv4 μ (fun y => Z₂ y σ) x :=
        fun μ => pderiv4_eq_of_eventuallyEq (hev σ) μ
      simp_rw [hcongr]
      exact congr_fun (h₂.commutes_stationary x hx₂) σ
  have hΦ_smooth : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (Set.univ ×ˢ U) := by
    intro μ p hp
    rcases hp.2 with hx₁ | hx₂
    · have hopen1 : IsOpen (Set.univ ×ˢ U₁ : Set (ℝ × Vec4)) := isOpen_univ.prod hU₁_open
      have hev : (fun q : ℝ × Vec4 => Φ q.1 q.2 μ) =ᶠ[𝓝 p] (fun q : ℝ × Vec4 => Φ₁ q.1 q.2 μ) := by
        filter_upwards [hopen1.mem_nhds ⟨trivial, hx₁⟩] with q hq
        rw [hΦ_on_1 q.1 q.2 hq.2]
      exact (((h₁.flow_smooth μ).contDiffAt (hopen1.mem_nhds ⟨trivial, hx₁⟩)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hopen2 : IsOpen (Set.univ ×ˢ U₂ : Set (ℝ × Vec4)) := isOpen_univ.prod hU₂_open
      have hev : (fun q : ℝ × Vec4 => Φ q.1 q.2 μ) =ᶠ[𝓝 p] (fun q : ℝ × Vec4 => Φ₂ q.1 q.2 μ) := by
        filter_upwards [hopen2.mem_nhds ⟨trivial, hx₂⟩] with q hq
        rw [hΦ_on_2 q.1 q.2 hq.2]
      exact (((h₂.flow_smooth μ).contDiffAt (hopen2.mem_nhds ⟨trivial, hx₂⟩)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hstat_mem : ∀ {W : Set Vec3} {x : Vec4} (s : ℝ),
      x ∈ stationaryCylinder4 W → stationaryFlow4 s x ∈ stationaryCylinder4 W := by
    intro W x s hx
    change spatialProj4 (stationaryFlow4 s x) ∈ W
    have : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [spatialProj4, stationaryFlow4, spacetimePoint4]
    rw [this]; exact hx
  refine ⟨Z, Φ,
    { killing := ⟨hZ_cd, hZ_kill⟩
      commutes_stationary := hZ_comm
      flow_smooth := hΦ_smooth
      flow_maps := fun θ x hx => by
        rcases hx with hx₁ | hx₂
        · rw [hΦ_on_1 θ x hx₁]; exact Or.inl (h₁.flow_maps θ x hx₁)
        · rw [hΦ_on_2 θ x hx₂]; exact Or.inr (h₂.flow_maps θ x hx₂)
      flow_zero := fun x hx => by
        rcases hx with hx₁ | hx₂
        · rw [hΦ_on_1 0 x hx₁]; exact h₁.flow_zero x hx₁
        · rw [hΦ_on_2 0 x hx₂]; exact h₂.flow_zero x hx₂
      flow_add := fun θ₁ θ₂ x hx => by
        rcases hx with hx₁ | hx₂
        · rw [hΦ_on_1 (θ₁ + θ₂) x hx₁, hΦ_on_1 θ₂ x hx₁,
              hΦ_on_1 θ₁ (Φ₁ θ₂ x) (h₁.flow_maps θ₂ x hx₁), h₁.flow_add θ₁ θ₂ x hx₁]
        · rw [hΦ_on_2 (θ₁ + θ₂) x hx₂, hΦ_on_2 θ₂ x hx₂,
              hΦ_on_2 θ₁ (Φ₂ θ₂ x) (h₂.flow_maps θ₂ x hx₂), h₂.flow_add θ₁ θ₂ x hx₂]
      flow_stationary := fun θ s x hx => by
        rcases hx with hx₁ | hx₂
        · rw [hΦ_on_1 θ (stationaryFlow4 s x) (hstat_mem s hx₁),
              hΦ_on_1 θ x hx₁, h₁.flow_stationary θ s x hx₁]
        · rw [hΦ_on_2 θ (stationaryFlow4 s x) (hstat_mem s hx₂),
              hΦ_on_2 θ x hx₂, h₂.flow_stationary θ s x hx₂]
      flow_generator := fun x hx μ => by
        rcases hx with hx₁ | hx₂
        · have hev : (fun θ => Φ θ x μ) = fun θ => Φ₁ θ x μ := by
            ext θ; rw [hΦ_on_1 θ x hx₁]
          rw [hev, hZ_on_1 x hx₁]; exact h₁.flow_generator x hx₁ μ
        · have hev : (fun θ => Φ θ x μ) = fun θ => Φ₂ θ x μ := by
            ext θ; rw [hΦ_on_2 θ x hx₂]
          rw [hev, hZ_on_2 x hx₂]; exact h₂.flow_generator x hx₂ μ
      flow_period := fun x hx => by
        rcases hx with hx₁ | hx₂
        · rw [hΦ_on_1 (2 * Real.pi) x hx₁]; exact h₁.flow_period x hx₁
        · rw [hΦ_on_2 (2 * Real.pi) x hx₂]; exact h₂.flow_period x hx₂
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hx₁, hne⟩ := h₁.effective_period θ h0 h2pi
        exact ⟨x, Or.inl hx₁, by rw [hΦ_on_1 θ x hx₁]; exact hne⟩ },
    fun x hx₁ => ⟨hZ_on_1 x hx₁, fun θ => hΦ_on_1 θ x hx₁⟩,
    fun x hx₂ => ⟨hZ_on_2 x hx₂, fun θ => hΦ_on_2 θ x hx₂⟩⟩

/-! ### 4. Smooth compact cutoff and global stationary flow construction -/

private lemma contDiff_euclidNormSq3_sub (c : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => euclidNormSq3 (q - c)) := by
  unfold euclidNormSq3
  refine ContDiff.sum fun i _ => ?_
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q i - c i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).sub contDiff_const
  simpa only [Pi.sub_apply] using hi.pow 2

/-- Smooth (`C^∞`) spatial cutoff `χ : ℝ³ → ℝ` equal to `1` on an open neighborhood `V₁` of a
compact set `C_slice ⊆ V₀` (`IsOpen V₀`) and equal to `0` outside a compact subset `K_supp ⊆ V₀`. -/
lemma exists_smooth_compact_cutoff3
    {V₀ C_slice : Set Vec3} (hV₀ : IsOpen V₀) (hC_cpt : IsCompact C_slice)
    (hC_sub : C_slice ⊆ V₀) :
    ∃ (V₁ K_supp : Set Vec3) (χ : Vec3 → ℝ),
      IsOpen V₁ ∧ IsCompact K_supp ∧
      C_slice ⊆ V₁ ∧ V₁ ⊆ K_supp ∧ K_supp ⊆ V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ q ∈ V₁, χ q = 1) ∧
      (∀ q, q ∉ K_supp → χ q = 0) := by
  have hrad : ∀ c : C_slice, ∃ R > 0, closedBall (c : Vec3) (2 * R) ⊆ V₀ := by
    intro c
    obtain ⟨R₀, hR₀, hsub⟩ := Metric.isOpen_iff.mp hV₀ c.1 (hC_sub c.2)
    refine ⟨R₀ / 3, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hsub
  choose R_c hR_c hball_c using hrad
  let E_open : C_slice → Set Vec3 :=
    fun c => {q : Vec3 | euclidNormSq3 (q - c.1) < (R_c c) ^ 2}
  let E_closed : C_slice → Set Vec3 :=
    fun c => {q : Vec3 | euclidNormSq3 (q - c.1) ≤ 2 * (R_c c) ^ 2}
  have hE_open : ∀ c : C_slice, IsOpen (E_open c) := fun c =>
    isOpen_lt (contDiff_euclidNormSq3_sub c.1).continuous continuous_const
  have hE_closed_sub_ball : ∀ c : C_slice, E_closed c ⊆ closedBall (c : Vec3) (2 * R_c c) := by
    intro c q hq
    have h2R_nn : 0 ≤ 2 * R_c c := by linarith [hR_c c]
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg h2R_nn]
    intro i
    rw [Real.norm_eq_abs]
    have hi : (q i - c.1 i) ^ 2 ≤ euclidNormSq3 (q - c.1) :=
      Finset.single_le_sum (f := fun j => (q j - c.1 j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : (q i - c.1 i) ^ 2 ≤ (2 * R_c c) ^ 2 := by
      have : 2 * (R_c c) ^ 2 ≤ (2 * R_c c) ^ 2 := by nlinarith [hR_c c]
      exact hi.trans (hq.trans this)
    have habs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq h2R_nn] at habs
    exact habs
  have hE_closed_cpt : ∀ c : C_slice, IsCompact (E_closed c) := fun c =>
    (isCompact_closedBall (c : Vec3) (2 * R_c c)).of_isClosed_subset
      (isClosed_le (contDiff_euclidNormSq3_sub c.1).continuous continuous_const)
      (hE_closed_sub_ball c)
  have hC_cov : C_slice ⊆ ⋃ c : C_slice, E_open c := by
    intro q hq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    show euclidNormSq3 (q - q) < (R_c ⟨q, hq⟩) ^ 2
    have h0 : euclidNormSq3 (q - q) = 0 := by unfold euclidNormSq3; simp
    rw [h0]; exact sq_pos_of_pos (hR_c ⟨q, hq⟩)
  obtain ⟨S_fin, hS_cov⟩ := hC_cpt.elim_finite_subcover E_open hE_open hC_cov
  let V₁ : Set Vec3 := ⋃ c ∈ S_fin, E_open c
  let K_supp : Set Vec3 := ⋃ c ∈ S_fin, E_closed c
  have hV₁_open : IsOpen V₁ := isOpen_biUnion fun c _ => hE_open c
  have hK_cpt : IsCompact K_supp := S_fin.isCompact_biUnion fun c _ => hE_closed_cpt c
  have hV₁_sub_K : V₁ ⊆ K_supp := by
    refine iUnion₂_mono fun c _ q hq => ?_
    show euclidNormSq3 (q - c.1) ≤ 2 * (R_c c) ^ 2
    have : euclidNormSq3 (q - c.1) < (R_c c) ^ 2 := hq
    nlinarith [hR_c c]
  have hK_sub_V₀ : K_supp ⊆ V₀ :=
    iUnion₂_subset fun c _ => (hE_closed_sub_ball c).trans (hball_c c)
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let β : C_slice → Vec3 → ℝ :=
    fun c q => bump (euclidNormSq3 (q - c.1) / (2 * (R_c c) ^ 2))
  let χ : Vec3 → ℝ := fun q => 1 - ∏ c ∈ S_fin, (1 - β c q)
  have hβ_cd : ∀ c : C_slice, ContDiff ℝ (⊤ : ℕ∞) (β c) := fun c =>
    (bump.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_euclidNormSq3_sub c.1).div_const (2 * (R_c c) ^ 2))
  have hprod_cd : ∀ s : Finset C_slice, ContDiff ℝ (⊤ : ℕ∞) (fun q => ∏ c ∈ s, (1 - β c q)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Vec3 => (1 : ℝ))
    | @insert c s hc ih =>
      have heq : (fun q => ∏ c' ∈ insert c s, (1 - β c' q)) =
          fun q => (1 - β c q) * ∏ c' ∈ s, (1 - β c' q) := by
        ext q; exact Finset.prod_insert hc
      rw [heq]
      exact (contDiff_const.sub (hβ_cd c)).mul ih
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub (hprod_cd S_fin)
  have hχ_one : ∀ q ∈ V₁, χ q = 1 := by
    intro q hq
    obtain ⟨c₀, hc₀_mem, hq_c₀⟩ := mem_iUnion₂.mp hq
    have hβ1 : β c₀ q = 1 := by
      apply bump.one_of_mem_closedBall
      have hden : 0 < 2 * (R_c c₀) ^ 2 := by have := hR_c c₀; positivity
      rw [mem_closedBall, Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (euclidNormSq3_nonneg _) (le_of_lt hden))]
      change euclidNormSq3 (q - c₀.1) / (2 * (R_c c₀) ^ 2) ≤ 1 / 2
      rw [div_le_iff₀ hden]
      have : euclidNormSq3 (q - c₀.1) < (R_c c₀) ^ 2 := hq_c₀
      linarith
    have hprod0 : (∏ c ∈ S_fin, (1 - β c q)) = 0 :=
      Finset.prod_eq_zero hc₀_mem (by rw [hβ1, sub_self])
    dsimp [χ]; rw [hprod0, sub_zero]
  have hχ_zero : ∀ q, q ∉ K_supp → χ q = 0 := by
    intro q hq_not
    have hprod1 : (∏ c ∈ S_fin, (1 - β c q)) = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hnot_c : q ∉ E_closed c := fun hqc => hq_not (mem_iUnion₂.mpr ⟨c, hc, hqc⟩)
      have hgt : 2 * (R_c c) ^ 2 < euclidNormSq3 (q - c.1) := lt_of_not_ge hnot_c
      have hβ0 : β c q = 0 := by
        apply bump.zero_of_le_dist
        have hden : 0 < 2 * (R_c c) ^ 2 := by have := hR_c c; positivity
        rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (euclidNormSq3_nonneg _) (le_of_lt hden))]
        change (1 : ℝ) ≤ euclidNormSq3 (q - c.1) / (2 * (R_c c) ^ 2)
        rw [le_div_iff₀ hden]; linarith
      rw [hβ0, sub_zero]
    dsimp [χ]; rw [hprod1, sub_self]
  exact ⟨V₁, K_supp, χ, hV₁_open, hK_cpt, hS_cov, hV₁_sub_K, hK_sub_V₀, hχ_cd, hχ_one, hχ_zero⟩

private lemma iterate_comm_comp {α : Type*} {f g : α → α}
    (hcomm : ∀ x, f (g x) = g (f x)) (n : ℕ) (x : α) :
    (f^[n]) ((g^[n]) x) = ((fun y => f (g y))^[n]) x := by
  have h_fn_g : ∀ m : ℕ, ∀ y : α, (f^[m]) (g y) = g ((f^[m]) y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ihm =>
      intro y
      simp only [Function.iterate_succ_apply', ihm, hcomm]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', h_fn_g n, ih]

/-- Uniform short-time global `C^∞` stationary flow `Ψ_step : ℝ → Vec4 → Vec4` on
`Ioo (-ε_min) ε_min ×ˢ univ` for a globally smooth time-independent vector field `Z_cut`
whose spatial support is contained in a compact set `K_supp ⊆ Vec3`. -/
private lemma exists_uniform_short_time_stationary_flow4
    {K_supp : Set Vec3} (hK_cpt : IsCompact K_supp)
    {Z_cut : VecField4} (hZ_cd : ContDiff ℝ (⊤ : ℕ∞) Z_cut)
    (hZ_stat : ∀ s : ℝ, ∀ x : Vec4, Z_cut (stationaryFlow4 s x) = Z_cut x)
    (hZ_zero : ∀ x : Vec4, spatialProj4 x ∉ K_supp → Z_cut x = 0) :
    ∃ (ε_min : ℝ) (Ψ_step : ℝ → Vec4 → Vec4),
      0 < ε_min ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Ψ_step p.1 p.2)
        (Ioo (-ε_min) ε_min ×ˢ Set.univ) ∧
      (∀ x : Vec4, Ψ_step 0 x = x) ∧
      (∀ τ s : ℝ, ∀ x : Vec4, Ψ_step τ (stationaryFlow4 s x) = stationaryFlow4 s (Ψ_step τ x)) ∧
      (∀ x : Vec4, ∀ τ ∈ Ioo (-ε_min) ε_min, ∀ μ : Fin 4,
        HasDerivAt (fun t => Ψ_step t x μ) (Z_cut (Ψ_step τ x) μ) τ) := by
  have hZ_cd_on : ContDiffOn ℝ (⊤ : ℕ∞) Z_cut Set.univ := hZ_cd.contDiffOn
  have hZ_cd1 : ContDiffOn ℝ 1 Z_cut Set.univ := (hZ_cd.of_le (by simp)).contDiffOn
  have hloc : ∀ q : K_supp,
      ∃ (r ε : ℝ) (ψ : Vec4 → ℝ → Vec4),
        0 < r ∧ 0 < ε ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ)
          (ball (spacetimePoint4 0 q.1) r ×ˢ Ioo (-ε) ε) ∧
        (∀ x ∈ ball (spacetimePoint4 0 q.1) r, ψ x 0 = x) ∧
        (∀ x ∈ ball (spacetimePoint4 0 q.1) r, ∀ t ∈ Ioo (-ε) ε,
          HasDerivAt (ψ x) (Z_cut (ψ x t)) t) := by
    intro q
    obtain ⟨r, ε, ψ, hr, hε, _, hcd, h0, hode⟩ :=
      exists_smooth_ode_flow isOpen_univ hZ_cd_on (spacetimePoint4 0 q.1) trivial
    exact ⟨r, ε, ψ, hr, hε, hcd, h0, fun x hx t ht => (hode x hx t ht).2⟩
  choose r_q ε_q ψ_q hr_q hε_q hψ_cd hψ0 hψ_ode using hloc
  obtain ⟨S_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover
    (fun q : K_supp => ball q.1 (r_q q))
    (fun _ => isOpen_ball)
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr_q ⟨q, hq⟩)⟩)
  let ε_min : ℝ := S_fin.fold min 1 ε_q
  have hε_min_pos : 0 < ε_min := by
    dsimp [ε_min]; rw [Finset.lt_fold_min]
    exact ⟨zero_lt_one, fun q _ => hε_q q⟩
  have hε_min_le : ∀ q ∈ S_fin, ε_min ≤ ε_q q := by
    intro q hq
    by_contra hlt; push Not at hlt
    have h1 : ε_q q < ε_min := hlt
    dsimp [ε_min] at h1; rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 q hq)
  let φ_q : K_supp → Vec4 → ℝ → Vec4 := fun q x τ =>
    stationaryFlow4 (x 0) (ψ_q q (spacetimePoint4 0 (spatialProj4 x)) τ)
  have hsp0_in_ball : ∀ (q : K_supp) {x : Vec4},
      spatialProj4 x ∈ ball q.1 (r_q q) →
      spacetimePoint4 0 (spatialProj4 x) ∈ ball (spacetimePoint4 0 q.1) (r_q q) := by
    intro q x hx
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (hr_q q)]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · simp [spacetimePoint4, hr_q q]
    · intro i
      have hi := (pi_norm_lt_iff (hr_q q)).mp (by simpa [dist_eq_norm] using mem_ball.mp hx) i
      simpa [spacetimePoint4, spatialProj4] using hi
  have hstat_decomp : ∀ x : Vec4, stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) = x := by
    intro x; ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hφ_zero : ∀ (q : K_supp) {x : Vec4},
      spatialProj4 x ∈ ball q.1 (r_q q) → φ_q q x 0 = x := by
    intro q x hx
    dsimp [φ_q]
    rw [hψ0 q _ (hsp0_in_ball q hx), hstat_decomp x]
  have hφ_stat : ∀ (q : K_supp) (s : ℝ) (x : Vec4) (τ : ℝ),
      φ_q q (stationaryFlow4 s x) τ = stationaryFlow4 s (φ_q q x τ) := by
    intro q s x τ
    have hproj_eq : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    dsimp [φ_q]; rw [hproj_eq]
    ext μ; refine Fin.cases ?_ ?_ μ <;>
      simp [stationaryFlow4, spacetimePoint4, spatialProj4, add_comm, add_assoc]
  have hφ_ode : ∀ (q : K_supp) {x : Vec4},
      spatialProj4 x ∈ ball q.1 (r_q q) →
      ∀ τ ∈ Ioo (-ε_q q) (ε_q q), ∀ μ : Fin 4,
        HasDerivAt (fun t => φ_q q x t μ) (Z_cut (φ_q q x τ) μ) τ := by
    intro q x hx τ hτ μ
    have hψ_d := hψ_ode q _ (hsp0_in_ball q hx) τ hτ
    have hψ_pi : ∀ ν : Fin 4,
        HasDerivAt (fun t => ψ_q q (spacetimePoint4 0 (spatialProj4 x)) t ν)
          (Z_cut (ψ_q q (spacetimePoint4 0 (spatialProj4 x)) τ) ν) τ := by
      intro ν
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).hasFDerivAt.comp_hasDerivAt
        τ hψ_d
      convert hc using 1 <;> rfl
    have hZ_eq : Z_cut (φ_q q x τ) = Z_cut (ψ_q q (spacetimePoint4 0 (spatialProj4 x)) τ) :=
      hZ_stat (x 0) _
    rw [hZ_eq]
    refine Fin.cases ?_ ?_ μ
    · have hsum := (hψ_pi 0).add_const (x 0)
      convert hsum using 1
      ext t; simp [φ_q, stationaryFlow4, add_comm]
    · intro i
      convert hψ_pi i.succ using 1
      rfl
  have hproj4_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) :=
    fun μ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have hstatFlow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => stationaryFlow4 p.1 p.2) := by
    rw [contDiff_pi]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · simpa [Function.comp_def, stationaryFlow4, spacetimePoint4] using
        ((hproj4_cd 0).comp contDiff_snd).add contDiff_fst
    · intro i
      simpa [Function.comp_def, stationaryFlow4, spacetimePoint4, spatialProj4] using
        (hproj4_cd i.succ).comp contDiff_snd
  have hφ_cd : ∀ q : K_supp,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => φ_q q p.2 p.1)
        (Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q))) := by
    intro q
    let g_in : ℝ × Vec4 → Vec4 × ℝ :=
      fun p => (spacetimePoint4 0 (spatialProj4 p.2), p.1)
    have hgin_cd : ContDiff ℝ (⊤ : ℕ∞) g_in :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk
        (contDiff_spatialProj4.comp contDiff_snd))).prodMk contDiff_fst
    have hgin_maps : MapsTo g_in
        (Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q)))
        (ball (spacetimePoint4 0 q.1) (r_q q) ×ˢ Ioo (-ε_q q) (ε_q q)) :=
      fun p hp => ⟨hsp0_in_ball q hp.2, hp.1⟩
    have hcomp_ψ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => ψ_q q (spacetimePoint4 0 (spatialProj4 p.2)) p.1)
        (Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q))) :=
      (hψ_cd q).comp hgin_cd.contDiffOn hgin_maps
    have hp2_0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 0)
        (Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q))) :=
      ((hproj4_cd 0).comp contDiff_snd).contDiffOn
    have hpair : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (p.2 0, ψ_q q (spacetimePoint4 0 (spatialProj4 p.2)) p.1))
        (Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q))) :=
      hp2_0_cd.prodMk hcomp_ψ
    exact hstatFlow_cd.comp_contDiffOn hpair
  classical
  let Ψ_step : ℝ → Vec4 → Vec4 := fun τ x =>
    if h : ∃ q ∈ S_fin, spatialProj4 x ∈ ball q.1 (r_q q) then
      φ_q (Classical.choose h) x τ
    else
      x
  have hΨ_eq_φ : ∀ q ∈ S_fin, ∀ {x : Vec4},
      spatialProj4 x ∈ ball q.1 (r_q q) →
      ∀ τ ∈ Ioo (-ε_min) ε_min, Ψ_step τ x = φ_q q x τ := by
    intro q hqS x hx τ hτ
    have hex : ∃ q' ∈ S_fin, spatialProj4 x ∈ ball q'.1 (r_q q') := ⟨q, hqS, hx⟩
    have hdite : Ψ_step τ x = φ_q (Classical.choose hex) x τ := by
      dsimp [Ψ_step]; split_ifs; rfl
    rw [hdite]
    let q₁ := Classical.choose hex
    obtain ⟨hq₁S, hx₁⟩ := Classical.choose_spec hex
    let a : ℝ := min 0 τ
    let b : ℝ := max 0 τ
    have ha_gt : -ε_min < a := lt_min (neg_lt_zero.mpr hε_min_pos) hτ.1
    have hb_lt : b < ε_min := max_lt hε_min_pos hτ.2
    have hsub_q : Icc a b ⊆ Ioo (-ε_q q) (ε_q q) := fun s hs =>
      ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le q hqS)) (lt_of_lt_of_le ha_gt hs.1),
       lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le q hqS))⟩
    have hsub_q₁ : Icc a b ⊆ Ioo (-ε_q q₁) (ε_q q₁) := fun s hs =>
      ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le q₁ hq₁S)) (lt_of_lt_of_le ha_gt hs.1),
       lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le q₁ hq₁S))⟩
    exact ode_unique_on_Icc isOpen_univ hZ_cd1
      ⟨min_le_left 0 τ, le_max_left 0 τ⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs μ => hφ_ode q₁ hx₁ s (hsub_q₁ hs) μ)
      (fun s hs μ => hφ_ode q hx s (hsub_q hs) μ)
      (by rw [hφ_zero q₁ hx₁, hφ_zero q hx])
      τ ⟨min_le_right 0 τ, le_max_right 0 τ⟩
  have hΨ_eq_const : ∀ {x : Vec4},
      spatialProj4 x ∉ K_supp →
      ∀ τ ∈ Ioo (-ε_min) ε_min, Ψ_step τ x = x := by
    intro x hx_not τ hτ
    dsimp [Ψ_step]
    split_ifs with hex
    · let q₁ := Classical.choose hex
      obtain ⟨hq₁S, hx₁⟩ := Classical.choose_spec hex
      let a : ℝ := min 0 τ
      let b : ℝ := max 0 τ
      have ha_gt : -ε_min < a := lt_min (neg_lt_zero.mpr hε_min_pos) hτ.1
      have hb_lt : b < ε_min := max_lt hε_min_pos hτ.2
      have hsub_q₁ : Icc a b ⊆ Ioo (-ε_q q₁) (ε_q q₁) := fun s hs =>
        ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le q₁ hq₁S)) (lt_of_lt_of_le ha_gt hs.1),
         lt_of_le_of_lt hs.2 (lt_of_lt_of_le hb_lt (hε_min_le q₁ hq₁S))⟩
      exact ode_unique_on_Icc isOpen_univ hZ_cd1
        ⟨min_le_left 0 τ, le_max_left 0 τ⟩
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun s hs μ => hφ_ode q₁ hx₁ s (hsub_q₁ hs) μ)
        (fun s _ μ => by rw [hZ_zero x hx_not]; exact hasDerivAt_const s (x μ))
        (hφ_zero q₁ hx₁)
        τ ⟨min_le_right 0 τ, le_max_right 0 τ⟩
    · rfl
  refine ⟨ε_min, Ψ_step, hε_min_pos, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hK : spatialProj4 p.2 ∈ K_supp
    · obtain ⟨q, hqS, hxp⟩ := mem_iUnion₂.mp (hS_cov hK)
      let U_chart : Set (ℝ × Vec4) :=
        Ioo (-ε_min) ε_min ×ˢ stationaryCylinder4 (ball q.1 (r_q q))
      have hU_open : IsOpen U_chart :=
        isOpen_Ioo.prod (isOpen_stationaryCylinder4 isOpen_ball)
      have hp_chart : p ∈ U_chart := ⟨hp.1, hxp⟩
      have hsub_chart : U_chart ⊆
          Ioo (-ε_q q) (ε_q q) ×ˢ stationaryCylinder4 (ball q.1 (r_q q)) :=
        fun z hz => ⟨⟨lt_of_le_of_lt (neg_le_neg (hε_min_le q hqS)) hz.1.1,
                      lt_of_lt_of_le hz.1.2 (hε_min_le q hqS)⟩, hz.2⟩
      have hev : (fun z : ℝ × Vec4 => Ψ_step z.1 z.2) =ᶠ[𝓝 p]
          (fun z : ℝ × Vec4 => φ_q q z.2 z.1) := by
        filter_upwards [hU_open.mem_nhds hp_chart] with z hz
        exact hΨ_eq_φ q hqS hz.2 z.1 hz.1
      exact (((hφ_cd q).mono hsub_chart).contDiffAt
        (hU_open.mem_nhds hp_chart) |>.congr_of_eventuallyEq hev).contDiffWithinAt
    · let U_out : Set (ℝ × Vec4) :=
        Ioo (-ε_min) ε_min ×ˢ stationaryCylinder4 (K_suppᶜ)
      have hU_open : IsOpen U_out :=
        isOpen_Ioo.prod (isOpen_stationaryCylinder4 hK_cpt.isClosed.isOpen_compl)
      have hp_out : p ∈ U_out := ⟨hp.1, hK⟩
      have hev : (fun z : ℝ × Vec4 => Ψ_step z.1 z.2) =ᶠ[𝓝 p]
          (fun z : ℝ × Vec4 => z.2) := by
        filter_upwards [hU_open.mem_nhds hp_out] with z hz
        exact hΨ_eq_const hz.2 z.1 hz.1
      exact (contDiff_snd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro x
    dsimp [Ψ_step]
    split_ifs with hex
    · exact hφ_zero (Classical.choose hex) (Classical.choose_spec hex).2
    · rfl
  · intro τ s x
    have hproj_eq : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    dsimp [Ψ_step]
    simp only [hproj_eq]
    split_ifs with hex
    · exact hφ_stat (Classical.choose hex) s x τ
    · rfl
  · intro x τ hτ μ
    by_cases hK : spatialProj4 x ∈ K_supp
    · obtain ⟨q, hqS, hxp⟩ := mem_iUnion₂.mp (hS_cov hK)
      have hev : (fun t => Ψ_step t x μ) =ᶠ[𝓝 τ] (fun t => φ_q q x t μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
        rw [hΨ_eq_φ q hqS hxp t ht]
      rw [hΨ_eq_φ q hqS hxp τ hτ]
      have hτ_q : τ ∈ Ioo (-ε_q q) (ε_q q) :=
        ⟨lt_of_le_of_lt (neg_le_neg (hε_min_le q hqS)) hτ.1,
         lt_of_lt_of_le hτ.2 (hε_min_le q hqS)⟩
      exact (hφ_ode q hxp τ hτ_q μ).congr_of_eventuallyEq hev
    · have hev : (fun t => Ψ_step t x μ) =ᶠ[𝓝 τ] (fun _ => x μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
        rw [hΨ_eq_const hK t ht]
      rw [hΨ_eq_const hK τ hτ, hZ_zero x hK]
      exact (hasDerivAt_const τ (x μ)).congr_of_eventuallyEq hev

/-- Global complete `C^∞` stationary flow `Φ_cut : ℝ → Vec4 → Vec4` of a cutoff stationary vector
field `Z_cut` agreeing with `Z_loc` on an open neighborhood `V₁ ⊆ V₀` of a compact spatial slice
`C_slice ⊆ V₀`. -/
lemma exists_global_stationary_cutoff_flow4
    {V₀ C_slice : Set Vec3} (hV₀ : IsOpen V₀) (hC_cpt : IsCompact C_slice)
    (hC_sub : C_slice ⊆ V₀)
    {Z_loc : VecField4}
    (hZ_loc_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_loc x μ) (stationaryCylinder4 V₀))
    (hZ_loc_time : ∀ q ∈ V₀, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) :
    ∃ (V₁ : Set Vec3) (Z_cut : VecField4) (Φ_cut : ℝ → Vec4 → Vec4),
      IsOpen V₁ ∧ C_slice ⊆ V₁ ∧ V₁ ⊆ V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) Z_cut ∧
      (∀ s : ℝ, ∀ x : Vec4, Z_cut (stationaryFlow4 s x) = Z_cut x) ∧
      (∀ x ∈ stationaryCylinder4 V₁, Z_cut x = Z_loc x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut p.1 p.2) ∧
      (∀ x : Vec4, Φ_cut 0 x = x) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x : Vec4, Φ_cut (θ₁ + θ₂) x = Φ_cut θ₁ (Φ_cut θ₂ x)) ∧
      (∀ θ s : ℝ, ∀ x : Vec4, Φ_cut θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ_cut θ x)) ∧
      (∀ θ : ℝ, ∀ x : Vec4, ∀ μ : Fin 4,
        HasDerivAt (fun τ => Φ_cut τ x μ) (Z_cut (Φ_cut θ x) μ) θ) := by
  obtain ⟨V₁, K_supp, χ, hV₁_open, hK_cpt, hC_V₁, hV₁_K, hK_V₀, hχ_cd, hχ_one, hχ_zero⟩ :=
    exists_smooth_compact_cutoff3 hV₀ hC_cpt hC_sub
  let Z_cut : VecField4 :=
    fun x => χ (spatialProj4 x) • Z_loc (spacetimePoint4 0 (spatialProj4 x))
  have hZ_cut_stat : ∀ s : ℝ, ∀ x : Vec4, Z_cut (stationaryFlow4 s x) = Z_cut x := by
    intro s x
    have hproj : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    dsimp [Z_cut]; rw [hproj]
  have hZ_cut_zero : ∀ x : Vec4, spatialProj4 x ∉ K_supp → Z_cut x = 0 := by
    intro x hx; dsimp [Z_cut]; rw [hχ_zero _ hx, zero_smul]
  have hZ_cut_V₁ : ∀ x ∈ stationaryCylinder4 V₁, Z_cut x = Z_loc x := by
    intro x hx
    have hq_V₀ : spatialProj4 x ∈ V₀ := hK_V₀ (hV₁_K hx)
    have hdecomp : spacetimePoint4 (x 0) (spatialProj4 x) = x := by
      ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4, spatialProj4]
    dsimp [Z_cut]
    rw [hχ_one _ hx, one_smul, ← hZ_loc_time _ hq_V₀ (x 0), hdecomp]
  have hZ_cut_cd : ContDiff ℝ (⊤ : ℕ∞) Z_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hK : spatialProj4 x ∈ K_supp
    · have hx_V₀ : x ∈ stationaryCylinder4 V₀ := hK_V₀ hK
      have hU_open : IsOpen (stationaryCylinder4 V₀) := isOpen_stationaryCylinder4 hV₀
      have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => spacetimePoint4 0 (spatialProj4 y)) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_spatialProj4)
      have hsp0_maps : MapsTo (fun y : Vec4 => spacetimePoint4 0 (spatialProj4 y))
          (stationaryCylinder4 V₀) (stationaryCylinder4 V₀) := by
        intro y hy
        change spatialProj4 (spacetimePoint4 0 (spatialProj4 y)) ∈ V₀
        have : spatialProj4 (spacetimePoint4 0 (spatialProj4 y)) = spatialProj4 y := by
          ext i; simp [spacetimePoint4, spatialProj4]
        rw [this]; exact hy
      have hZ0_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y : Vec4 => Z_loc (spacetimePoint4 0 (spatialProj4 y)))
          (stationaryCylinder4 V₀) :=
        contDiffOn_pi.mpr fun μ => (hZ_loc_cd μ).comp hsp0_cd.contDiffOn hsp0_maps
      have hprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z_cut (stationaryCylinder4 V₀) :=
        ((hχ_cd.comp contDiff_spatialProj4).contDiffOn).smul hZ0_cd
      exact hprod_cd.contDiffAt (hU_open.mem_nhds hx_V₀)
    · have hU_open : IsOpen (stationaryCylinder4 (K_suppᶜ)) :=
        isOpen_stationaryCylinder4 hK_cpt.isClosed.isOpen_compl
      have hev : Z_cut =ᶠ[𝓝 x] fun _ => (0 : Vec4) := by
        filter_upwards [hU_open.mem_nhds hK] with y hy
        exact hZ_cut_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Build the uniform short-time stationary flow `Ψ_step` on `Ioo (-ε_min) ε_min ×ˢ univ`
  obtain ⟨ε_min, Ψ_step, hε_min_pos, hΨ_cd, hΨ0, hΨ_stat, hΨ_ode⟩ :=
    exists_uniform_short_time_stationary_flow4 hK_cpt hZ_cut_cd hZ_cut_stat hZ_cut_zero
  have hZ_cd1 : ContDiffOn ℝ 1 Z_cut Set.univ := (hZ_cut_cd.of_le (by simp)).contDiffOn
  -- Short-time local semigroup law for `Ψ_step` whenever `|τ₁|, |τ₂|, |τ₁ + τ₂| < ε_min`
  have hΨ_add : ∀ {τ₁ τ₂ : ℝ},
      |τ₁| < ε_min → |τ₂| < ε_min → |τ₁ + τ₂| < ε_min →
      ∀ x : Vec4, Ψ_step (τ₁ + τ₂) x = Ψ_step τ₁ (Ψ_step τ₂ x) := by
    intro τ₁ τ₂ h1 h2 h12 x
    let a : ℝ := min 0 τ₁
    let b : ℝ := max 0 τ₁
    have hsub1 : ∀ s ∈ Icc a b, s ∈ Ioo (-ε_min) ε_min := fun s hs => by
      obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
      exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hε_min_pos) h1l) hs.1,
             lt_of_le_of_lt hs.2 (max_lt hε_min_pos h1u)⟩
    have hsub12 : ∀ s ∈ Icc a b, s + τ₂ ∈ Ioo (-ε_min) ε_min := fun s hs => by
      obtain ⟨h2l, h2u⟩ := abs_lt.mp h2
      obtain ⟨h12l, h12u⟩ := abs_lt.mp h12
      rcases le_total 0 τ₁ with h01 | h10
      · have hsa : 0 ≤ s := by have h' := hs.1; dsimp [a] at h'; rwa [min_eq_left h01] at h'
        have hsb : s ≤ τ₁ := by have h' := hs.2; dsimp [b] at h'; rwa [max_eq_right h01] at h'
        exact ⟨by linarith, by linarith⟩
      · have hsa : τ₁ ≤ s := by have h' := hs.1; dsimp [a] at h'; rwa [min_eq_right h10] at h'
        have hsb : s ≤ 0 := by have h' := hs.2; dsimp [b] at h'; rwa [max_eq_left h10] at h'
        exact ⟨by linarith, by linarith⟩
    exact ode_unique_on_Icc isOpen_univ hZ_cd1
      ⟨min_le_left 0 τ₁, le_max_left 0 τ₁⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs μ => by
        have hsh : HasDerivAt (fun u : ℝ => u + τ₂) 1 s := by
          have h0 : HasDerivAt (fun u : ℝ => (1 : ℝ) * u + τ₂) ((1 : ℝ) * 1) s :=
            ((hasDerivAt_id s).const_mul (1 : ℝ)).add_const τ₂
          convert h0 using 1
          · ext u; ring
          · ring
        have hc := HasDerivAt.comp s (hΨ_ode x (s + τ₂) (hsub12 s hs) μ) hsh
        simpa only [Function.comp_def, mul_one] using hc)
      (fun s hs μ => hΨ_ode (Ψ_step τ₂ x) s (hsub1 s hs) μ)
      (by rw [zero_add, hΨ0 (Ψ_step τ₂ x)])
      τ₁ ⟨min_le_right 0 τ₁, le_max_right 0 τ₁⟩
  -- `(k + 1)`-fold iteration of small steps agrees with `Ψ_step ((k + 1) * τ)`
  have hΨ_iter_small : ∀ (k : ℕ) {τ : ℝ},
      ((k + 1 : ℕ) : ℝ) * |τ| < ε_min →
      ∀ x : Vec4, ((Ψ_step τ)^[k + 1]) x = Ψ_step (((k + 1 : ℕ) : ℝ) * τ) x := by
    intro k
    induction k with
    | zero => intro τ _ x; simp
    | succ k ih =>
      intro τ hlt x
      have hk1 : ((k + 1 : ℕ) : ℝ) * |τ| < ε_min := by
        have : ((k + 1 : ℕ) : ℝ) * |τ| ≤ ((k + 1 + 1 : ℕ) : ℝ) * |τ| := by
          push_cast; nlinarith [abs_nonneg τ]
        exact lt_of_le_of_lt this hlt
      have hτ1 : |τ| < ε_min := by
        have : 1 * |τ| ≤ ((k + 1 : ℕ) : ℝ) * |τ| := by
          push_cast; nlinarith [abs_nonneg τ]
        linarith
      have hsum_abs : |τ + ((k + 1 : ℕ) : ℝ) * τ| < ε_min := by
        have hrew : τ + ((k + 1 : ℕ) : ℝ) * τ = ((k + 1 + 1 : ℕ) : ℝ) * τ := by push_cast; ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ))]
        exact hlt
      have hkt_abs : |((k + 1 : ℕ) : ℝ) * τ| < ε_min := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact hk1
      rw [Function.iterate_succ_apply', ih hk1 x, ← hΨ_add hτ1 hkt_abs hsum_abs x]
      congr 1; push_cast; ring
  -- Subdivision independence: any `m, k ≥ 1` with `|θ / m| < ε_min` and `|θ / k| < ε_min` agree
  have hΨ_subdiv_eq : ∀ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {θ : ℝ},
      |θ / (m : ℝ)| < ε_min → |θ / (k : ℝ)| < ε_min →
      ∀ x : Vec4, ((Ψ_step (θ / (m : ℝ)))^[m]) x = ((Ψ_step (θ / (k : ℝ)))^[k]) x := by
    have h_mul : ∀ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {θ : ℝ},
        |θ / (m : ℝ)| < ε_min →
        ∀ x : Vec4,
          ((Ψ_step (θ / (m : ℝ)))^[m]) x = ((Ψ_step (θ / ((m * k : ℕ) : ℝ)))^[m * k]) x := by
      intro m k hm hk θ hm_lt x
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
      have hk_step_lt : ((k' + 1 : ℕ) : ℝ) * |θ / ((m * (k' + 1) : ℕ) : ℝ)| < ε_min := by
        have hdiv : ((k' + 1 : ℕ) : ℝ) * |θ / ((m * (k' + 1) : ℕ) : ℝ)| = |θ / (m : ℝ)| := by
          rw [Nat.cast_mul, abs_div, abs_div, abs_mul,
              abs_of_pos hm_pos, abs_of_pos hk_pos]
          field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
        rw [hdiv]; exact hm_lt
      have hinner : Ψ_step (θ / (m : ℝ)) = (Ψ_step (θ / ((m * (k' + 1) : ℕ) : ℝ)))^[k' + 1] := by
        ext y μ
        rw [hΨ_iter_small k' hk_step_lt y]
        have hmul_div : ((k' + 1 : ℕ) : ℝ) * (θ / ((m * (k' + 1) : ℕ) : ℝ)) = θ / (m : ℝ) := by
          rw [Nat.cast_mul]
          field_simp [ne_of_gt hm_pos, ne_of_gt hk_pos]
        rw [hmul_div]
      rw [hinner, ← Function.iterate_mul, Nat.mul_comm]
    intro m k hm hk θ hm_lt hk_lt x
    rw [h_mul hm hk hm_lt x, h_mul hk hm hk_lt x, Nat.mul_comm]
  -- Define `Φ_cut θ x` with step budget `δ = ε_min / 4`
  let δ : ℝ := ε_min / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let n_step : ℝ → ℕ := fun θ => Nat.floor (|θ| / δ) + 1
  let Φ_cut : ℝ → Vec4 → Vec4 :=
    fun θ x => ((Ψ_step (θ / (n_step θ : ℝ)))^[n_step θ]) x
  have hn_ge1 : ∀ θ : ℝ, 1 ≤ n_step θ := fun _ => Nat.le_add_left 1 _
  have hn_div_lt_δ : ∀ θ : ℝ, |θ / (n_step θ : ℝ)| < δ := by
    intro θ
    have hn_pos : (0 : ℝ) < (n_step θ : ℝ) := by dsimp [n_step]; positivity
    have hgt : |θ| / δ < (n_step θ : ℝ) := by
      dsimp [n_step]; push_cast
      exact Nat.lt_floor_add_one (|θ| / δ)
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hΦ_eq_M : ∀ {M : ℕ} (hM : 1 ≤ M) {θ : ℝ},
      |θ / (M : ℝ)| < ε_min →
      ∀ x : Vec4, Φ_cut θ x = ((Ψ_step (θ / (M : ℝ)))^[M]) x := by
    intro M hM θ hM_lt x
    dsimp [Φ_cut]
    exact hΨ_subdiv_eq (hn_ge1 θ) hM
      (lt_trans (hn_div_lt_δ θ) (by dsimp [δ]; linarith)) hM_lt x
  -- Iteration smoothness for any fixed `M : ℕ` on `{p : ℝ × Vec4 | |p.1 / M| < ε_min}`
  have hiter_cd : ∀ (M : ℕ),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => ((Ψ_step (p.1 / (M : ℝ)))^[M]) p.2)
        {p : ℝ × Vec4 | |p.1 / (M : ℝ)| < ε_min} := by
    intro M
    induction M with
    | zero =>
      simpa using (contDiff_snd.contDiffOn :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2) _)
    | succ M _ =>
      -- Prove by inner induction on `k ≤ M + 1` on the fixed domain `{|p.1 / (M + 1)| < ε_min}`
      let Dom : Set (ℝ × Vec4) := {p : ℝ × Vec4 | |p.1 / ((M + 1 : ℕ) : ℝ)| < ε_min}
      have h_k : ∀ k : ℕ,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × Vec4 => ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2) Dom := by
        intro k
        induction k with
        | zero => exact contDiff_snd.contDiffOn
        | succ k ihk =>
          have hstep_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : ℝ × Vec4 =>
                (p.1 / ((M + 1 : ℕ) : ℝ),
                 ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2)) Dom :=
            ((contDiff_fst.div_const ((M + 1 : ℕ) : ℝ)).contDiffOn).prodMk ihk
          have hmaps : MapsTo
              (fun p : ℝ × Vec4 =>
                (p.1 / ((M + 1 : ℕ) : ℝ),
                 ((Ψ_step (p.1 / ((M + 1 : ℕ) : ℝ)))^[k]) p.2))
              Dom (Ioo (-ε_min) ε_min ×ˢ Set.univ) :=
            fun p hp => ⟨abs_lt.mp hp, trivial⟩
          simpa only [Function.iterate_succ_apply', Function.comp_def] using
            hΨ_cd.comp hstep_cd hmaps
      exact h_k (M + 1)
  have hΦ_cut_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let M : ℕ := Nat.floor ((|p₀.1| + 1) / δ) + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    let U_p : Set (ℝ × Vec4) := {p : ℝ × Vec4 | |p.1| < |p₀.1| + 1}
    have hUp_open : IsOpen U_p :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hp₀_U : p₀ ∈ U_p := by show |p₀.1| < |p₀.1| + 1; linarith
    have hUp_sub : U_p ⊆ {p : ℝ × Vec4 | |p.1 / (M : ℝ)| < ε_min} := by
      intro p hp
      have hgt : (|p₀.1| + 1) / δ < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : |p.1| < (M : ℝ) * δ := by
        have := (div_lt_iff₀ hδ_pos).mp hgt
        have hp' : |p.1| < |p₀.1| + 1 := hp
        linarith
      have h2 : |p.1 / (M : ℝ)| < δ := by
        rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]; linarith
      exact lt_trans h2 (by dsimp [δ]; linarith)
    have hev : (fun p : ℝ × Vec4 => Φ_cut p.1 p.2) =ᶠ[𝓝 p₀]
        (fun p : ℝ × Vec4 => ((Ψ_step (p.1 / (M : ℝ)))^[M]) p.2) := by
      filter_upwards [hUp_open.mem_nhds hp₀_U] with p hp
      exact hΦ_eq_M hM_ge1 (hUp_sub hp) p.2
    exact ((hiter_cd M).contDiffAt
      ((isOpen_lt (continuous_abs.comp (continuous_fst.div_const _))
        continuous_const).mem_nhds (hUp_sub hp₀_U)) |>.congr_of_eventuallyEq hev)
  have hΦ_zero : ∀ x : Vec4, Φ_cut 0 x = x := by
    intro x
    rw [hΦ_eq_M le_rfl (by simp [hε_min_pos]) x]
    simp [hΨ0]
  have hΦ_stat : ∀ θ s : ℝ, ∀ x : Vec4,
      Φ_cut θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ_cut θ x) := by
    intro θ s x
    dsimp [Φ_cut]
    have hiter_stat : ∀ (k : ℕ) (τ : ℝ) (y : Vec4),
        ((Ψ_step τ)^[k]) (stationaryFlow4 s y) = stationaryFlow4 s (((Ψ_step τ)^[k]) y) := by
      intro k τ
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y; simp only [Function.iterate_succ_apply', ih, hΨ_stat]
    exact hiter_stat (n_step θ) _ x
  -- Local addition `Φ_cut (t + h) x = Ψ_step h (Φ_cut t x)` for all `t ∈ ℝ` and `|h| < δ`
  have hΦ_step_add : ∀ (t : ℝ) {h : ℝ}, |h| < δ → ∀ x : Vec4,
      Φ_cut (t + h) x = Ψ_step h (Φ_cut t x) := by
    intro t h hh x
    let M : ℕ := Nat.floor ((|t| + δ) / δ) + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
    obtain ⟨M', hM_eq⟩ := Nat.exists_eq_add_of_le' hM_ge1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    have hM_gt : (|t| + δ) / δ < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    have ht_div_δ : |t / (M : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hh_div_δ : |h / (M : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      nlinarith
    have hth_div_ε : |(t + h) / (M : ℝ)| < ε_min := by
      have : (t + h) / (M : ℝ) = t / (M : ℝ) + h / (M : ℝ) := add_div t h (M : ℝ)
      rw [this]
      have htri := abs_add_le (t / (M : ℝ)) (h / (M : ℝ))
      dsimp [δ] at ht_div_δ hh_div_δ
      linarith
    have hh_M_lt : ((M' + 1 : ℕ) : ℝ) * |h / (M : ℝ)| < ε_min := by
      rw [← hM_eq, abs_div, abs_of_pos hM_pos, mul_div_cancel₀ _ (ne_of_gt hM_pos)]
      dsimp [δ] at hh; linarith
    have hΨ_h_iter : ∀ y : Vec4, Ψ_step h y = ((Ψ_step (h / (M : ℝ)))^[M]) y := by
      intro y
      have hiter := hΨ_iter_small M' hh_M_lt y
      rw [← hM_eq, mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hiter
      exact hiter.symm
    have hcomm_ht : ∀ y : Vec4,
        Ψ_step (h / (M : ℝ)) (Ψ_step (t / (M : ℝ)) y) =
        Ψ_step (t / (M : ℝ)) (Ψ_step (h / (M : ℝ)) y) := by
      intro y
      have h1 : |h / (M : ℝ)| < ε_min := lt_trans hh_div_δ (by dsimp [δ]; linarith)
      have h2 : |t / (M : ℝ)| < ε_min := lt_trans ht_div_δ (by dsimp [δ]; linarith)
      have h12 : |h / (M : ℝ) + t / (M : ℝ)| < ε_min := by
        rw [add_comm, ← add_div]; exact hth_div_ε
      have h21 : |t / (M : ℝ) + h / (M : ℝ)| < ε_min := by
        rw [← add_div]; exact hth_div_ε
      rw [← hΨ_add h1 h2 h12 y, ← hΨ_add h2 h1 h21 y, add_comm]
    have hcomp_ht : (fun y => Ψ_step (h / (M : ℝ)) (Ψ_step (t / (M : ℝ)) y)) =
        Ψ_step ((t + h) / (M : ℝ)) := by
      ext y μ
      have h1 : |h / (M : ℝ)| < ε_min := lt_trans hh_div_δ (by dsimp [δ]; linarith)
      have h2 : |t / (M : ℝ)| < ε_min := lt_trans ht_div_δ (by dsimp [δ]; linarith)
      have h12 : |h / (M : ℝ) + t / (M : ℝ)| < ε_min := by
        rw [add_comm, ← add_div]; exact hth_div_ε
      rw [← hΨ_add h1 h2 h12 y, add_comm (h / _) (t / _), ← add_div]
    rw [hΦ_eq_M hM_ge1 (lt_trans ht_div_δ (by dsimp [δ]; linarith)) x,
        hΨ_h_iter,
        iterate_comm_comp hcomm_ht M x,
        hcomp_ht,
        ← hΦ_eq_M hM_ge1 hth_div_ε x]
  have hΦ_ode : ∀ θ : ℝ, ∀ x : Vec4, ∀ μ : Fin 4,
      HasDerivAt (fun τ => Φ_cut τ x μ) (Z_cut (Φ_cut θ x) μ) θ := by
    intro θ x μ
    let y : Vec4 := Φ_cut θ x
    have h0 : HasDerivAt (fun h : ℝ => Ψ_step h y μ) (Z_cut y μ) 0 := by
      simpa [hΨ0 y] using hΨ_ode y 0 ⟨neg_lt_zero.mpr hε_min_pos, hε_min_pos⟩ μ
    let g_sub : ℝ → ℝ := fun τ : ℝ => τ - θ
    have hsub : HasDerivAt g_sub 1 θ := by
      have hs : HasDerivAt (fun τ : ℝ => (1 : ℝ) * τ + (-θ)) ((1 : ℝ) * 1) θ :=
        ((hasDerivAt_id θ).const_mul (1 : ℝ)).add_const (-θ)
      convert hs using 1
      · ext τ; dsimp [g_sub]; ring
      · ring
    have h0' : HasDerivAt (fun h : ℝ => Ψ_step h y μ) (Z_cut y μ) (g_sub θ) := by
      dsimp [g_sub]; rw [sub_self]; exact h0
    have hcomp := HasDerivAt.comp θ h0' hsub
    rw [mul_one] at hcomp
    have hev : ((fun h : ℝ => Ψ_step h y μ) ∘ g_sub) =ᶠ[𝓝 θ] (fun τ : ℝ => Φ_cut τ x μ) := by
      filter_upwards [Metric.ball_mem_nhds θ hδ_pos] with τ hτ
      have hh : |τ - θ| < δ := by simpa [Real.dist_eq] using mem_ball.mp hτ
      dsimp [Function.comp_def, g_sub, y]
      have := hΦ_step_add θ hh x
      have hrew : θ + (τ - θ) = τ := by ring
      rw [hrew] at this
      rw [this]
    exact hcomp.congr_of_eventuallyEq hev.symm
  have hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ x : Vec4, Φ_cut (θ₁ + θ₂) x = Φ_cut θ₁ (Φ_cut θ₂ x) := by
    intro θ₁ θ₂ x
    let a : ℝ := min 0 θ₁
    let b : ℝ := max 0 θ₁
    exact ode_unique_on_Icc isOpen_univ hZ_cd1
      ⟨min_le_left 0 θ₁, le_max_left 0 θ₁⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ μ => by
        have hsh : HasDerivAt (fun u : ℝ => u + θ₂) 1 s := by
          have hs : HasDerivAt (fun u : ℝ => (1 : ℝ) * u + θ₂) ((1 : ℝ) * 1) s :=
            ((hasDerivAt_id s).const_mul (1 : ℝ)).add_const θ₂
          convert hs using 1
          · ext u; ring
          · ring
        have hc := HasDerivAt.comp s (hΦ_ode (s + θ₂) x μ) hsh
        simpa only [Function.comp_def, mul_one] using hc)
      (fun s _ μ => hΦ_ode s (Φ_cut θ₂ x) μ)
      (by rw [zero_add, hΦ_zero (Φ_cut θ₂ x)])
      θ₁ ⟨min_le_right 0 θ₁, le_max_right 0 θ₁⟩
  exact ⟨V₁, Z_cut, Φ_cut, hV₁_open, hC_V₁, hV₁_K.trans hK_V₀,
    hZ_cut_cd, hZ_cut_stat, hZ_cut_V₁, hΦ_cut_cd, hΦ_zero, hΦ_add, hΦ_stat, hΦ_ode⟩

/-! ### 5. Metric pullback invariance along Killing trajectories and compact-slice extension -/

private lemma hasDerivAt_pullbackSym2_4_zero_eq_lieDeriv4
    {g : Sym2Field4} {Ω : Set Vec4} (hg : IsSmoothLorentzianMetric4 g Ω)
    {Z_cut : VecField4} {Φ_cut : ℝ → Vec4 → Vec4}
    (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut p.1 p.2))
    (hΦ_zero : ∀ z : Vec4, Φ_cut 0 z = z)
    (hΦ_ode0 : ∀ z : Vec4, ∀ μ : Fin 4, HasDerivAt (fun h => Φ_cut h z μ) (Z_cut z μ) 0)
    {y : Vec4} (hy : y ∈ Ω) (m n : Fin 4) :
    HasDerivAt (fun h : ℝ => pullbackSym2_4 (Φ_cut h) g y m n)
      (lieDerivMetric4 Z_cut g y m n) 0 := by
  have hJ0 : ∀ k a : Fin 4, jacobianMat4 (Φ_cut 0) y k a = if a = k then 1 else 0 := by
    intro k a
    unfold jacobianMat4; simp only [Matrix.of_apply]
    have heq : (fun z : Vec4 => Φ_cut 0 z k) = fun z : Vec4 => z k := by
      ext z; rw [hΦ_zero z]
    rw [heq, pderiv4_coord a k y]
    simp [eq_comm]
  -- Mixed partial derivative `d/dh (jacobianMat4 (Φ_cut h) y k a)|_{h=0} = ∂_a Z_cut^k(y)`
  have hJ_hd : ∀ k a : Fin 4,
      HasDerivAt (fun h : ℝ => jacobianMat4 (Φ_cut h) y k a)
        (pderiv4 a (fun z => Z_cut z k) y) 0 := by
    intro k a
    let F : ℝ × Vec4 → ℝ := fun p => Φ_cut p.1 p.2 k
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).contDiff).comp hΦ_cd
    have hF2 : ContDiffAt ℝ 2 F (0, y) := (hF_cd.of_le (by simp)).contDiffAt
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ F) (0, y) :=
      (hF2.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
    let v₁ : ℝ × Vec4 := (1, 0)
    let v₂ : ℝ × Vec4 := (0, basisVec4 a)
    have hinr_at : ∀ h : ℝ,
        HasFDerivAt (fun z : Vec4 => (h, z)) (ContinuousLinearMap.inr ℝ ℝ Vec4) y := by
      intro h
      have h0 := ((ContinuousLinearMap.inr ℝ ℝ Vec4).hasFDerivAt (x := y)).const_add
        (h, (0 : Vec4))
      convert h0 using 1
      funext z
      exact Prod.ext (by simp) (by ext i; simp)
    have hZ_eq_fd : ∀ z : Vec4, fderiv ℝ F (0, z) v₁ = Z_cut z k := by
      intro z
      have hF_at : DifferentiableAt ℝ F (0, z) :=
        ((hF_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
          one_ne_zero
      have hcurve : HasDerivAt (fun h : ℝ => (h, z)) v₁ (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      have hc := hF_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
      have h1 : HasDerivAt (fun h : ℝ => F (h, z)) (fderiv ℝ F (0, z) v₁) 0 := by
        convert hc using 1; rfl
      exact h1.unique (hΦ_ode0 z k)
    have hJ_eq_fd : ∀ h : ℝ, jacobianMat4 (Φ_cut h) y k a = fderiv ℝ F (h, y) v₂ := by
      intro h
      unfold jacobianMat4 pderiv4; simp only [Matrix.of_apply]
      have hF_at : DifferentiableAt ℝ F (h, y) :=
        ((hF_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
          one_ne_zero
      have hc : HasFDerivAt (fun z : Vec4 => F (h, z))
          ((fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y :=
        hF_at.hasFDerivAt.comp y (hinr_at h)
      change fderiv ℝ (fun z : Vec4 => F (h, z)) y (basisVec4 a) = _
      rw [hc.fderiv]
      rfl
    let ev₂ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
    let ev₁ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₁
    have h_lhs : HasDerivAt (fun h : ℝ => fderiv ℝ F (h, y) v₂)
        (fderiv ℝ (fderiv ℝ F) (0, y) v₁ v₂) 0 := by
      have hcurve : HasDerivAt (fun h : ℝ => (h, y)) v₁ (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      have hc := (ev₂.hasFDerivAt.comp (0, y) hfd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcurve
      convert hc using 1 <;> rfl
    have h_rhs : pderiv4 a (fun z => Z_cut z k) y =
        fderiv ℝ (fderiv ℝ F) (0, y) v₂ v₁ := by
      have hfn : (fun z : Vec4 => Z_cut z k) = fun z : Vec4 => ev₁ (fderiv ℝ F (0, z)) := by
        ext z; dsimp [ev₁]; exact (hZ_eq_fd z).symm
      rw [hfn]
      unfold pderiv4
      have hc : HasFDerivAt (fun z : Vec4 => ev₁ (fderiv ℝ F (0, z)))
          ((ev₁.comp (fderiv ℝ (fderiv ℝ F) (0, y))).comp
            (ContinuousLinearMap.inr ℝ ℝ Vec4)) y :=
        (ev₁.hasFDerivAt.comp (0, y) hfd.hasFDerivAt).comp y (hinr_at 0)
      rw [hc.fderiv]
      rfl
    have hsymm : fderiv ℝ (fderiv ℝ F) (0, y) v₁ v₂ =
        fderiv ℝ (fderiv ℝ F) (0, y) v₂ v₁ :=
      (hF2.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω))).eq v₁ v₂
    have hJ_fun : (fun h : ℝ => jacobianMat4 (Φ_cut h) y k a) =
        fun h : ℝ => fderiv ℝ F (h, y) v₂ := by
      ext h; exact hJ_eq_fd h
    rw [hJ_fun, h_rhs, ← hsymm]
    exact h_lhs
  -- Metric derivative along `h ↦ Φ_cut h y` at `h = 0`
  have hg_hd : ∀ k l : Fin 4,
      HasDerivAt (fun h : ℝ => g (Φ_cut h y) k l)
        (∑ ρ : Fin 4, Z_cut y ρ * pderiv4 ρ (fun z => g z k l) y) 0 := by
    intro k l
    have hg_diff : DifferentiableAt ℝ (fun z => g z k l) (Φ_cut 0 y) := by
      rw [hΦ_zero y]
      exact (((hg.smooth k l).contDiffAt (hg.open_domain.mem_nhds hy)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hg_diff (hΦ_ode0 y)
    simpa only [hΦ_zero y] using hc
  -- Combine via product rule on `∑_{k,l} J_h^k_m * g(Φ_h y)_{kl} * J_h^l_n`
  have hfn : (fun h : ℝ => pullbackSym2_4 (Φ_cut h) g y m n) =
      fun h : ℝ => ∑ k : Fin 4, ∑ l : Fin 4,
        jacobianMat4 (Φ_cut h) y k m * g (Φ_cut h y) k l * jacobianMat4 (Φ_cut h) y l n := by
    ext h; exact pullbackSym2_4_apply (Φ_cut h) g y m n
  rw [hfn]
  have hsum_hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (((hJ_hd k m).fun_mul (hg_hd k l)).fun_mul (hJ_hd l n))
  have hgs : ∀ k l : Fin 4, g y k l = g y l k := fun k l => by
    have := congr_fun (congr_fun (hg.lorentzian y hy).symm l) k
    simpa [Matrix.transpose_apply] using this
  refine hsum_hd.congr_deriv ?_
  simp_rw [hΦ_zero y, hJ0]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_ite_outer : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∑ k : Fin 4, ∑ l : Fin 4, if m = k then f k l else 0) = ∑ l : Fin 4, f m l := by
    intro f; rw [Finset.sum_comm]; simp
  simp only [h_ite_outer]
  unfold lieDerivMetric4
  have hsym_sum : (∑ k : Fin 4, pderiv4 m (fun z => Z_cut z k) y * g y k n) =
      ∑ ρ : Fin 4, g y ρ n * pderiv4 m (fun z => Z_cut z ρ) y :=
    Finset.sum_congr rfl fun ρ _ => mul_comm _ _
  rw [hsym_sum]
  ring

/-- Along any trajectory `t ↦ Φ_cut t x₀` (`t ∈ [0, T]`, `0 ≤ T`) remaining in an open domain
`U_kill ⊆ Ω` on which `ℒ_{Z_cut} g = 0`, the diffeomorphism pullback `(Φ_cut T)^* g` at `x₀`
equals `g x₀`. -/
lemma pullbackSym2_4_eq_of_killing_trajectory4
    {g : Sym2Field4} {Ω U_kill : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω)
    (hU_sub : U_kill ⊆ Ω)
    {Z_cut : VecField4} {Φ_cut : ℝ → Vec4 → Vec4}
    (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_cut p.1 p.2))
    (hΦ_zero : ∀ z : Vec4, Φ_cut 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z : Vec4, Φ_cut (θ₁ + θ₂) z = Φ_cut θ₁ (Φ_cut θ₂ z))
    (hΦ_ode : ∀ θ : ℝ, ∀ z : Vec4, ∀ μ : Fin 4,
      HasDerivAt (fun τ => Φ_cut τ z μ) (Z_cut (Φ_cut θ z) μ) θ)
    (hkill : ∀ y ∈ U_kill, ∀ μ ν : Fin 4, lieDerivMetric4 Z_cut g y μ ν = 0)
    {x₀ : Vec4} {T : ℝ} (hT : 0 ≤ T)
    (htraj : ∀ t ∈ Icc 0 T, Φ_cut t x₀ ∈ U_kill) :
    pullbackSym2_4 (Φ_cut T) g x₀ = g x₀ := by
  have hΦ_t_diff : ∀ (t : ℝ) (z : Vec4), DifferentiableAt ℝ (Φ_cut t) z := by
    intro t z
    have hcd_z : ContDiff ℝ (⊤ : ℕ∞) (Φ_cut t) :=
      hΦ_cd.comp (contDiff_const.prodMk contDiff_id)
    exact ((hcd_z.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
      one_ne_zero
  -- Chain rule `(Φ_cut (t₀ + h))^* g x₀ = (DΦ_{t₀} x₀)ᵀ ((Φ_cut h)^* g (Φ_cut t₀ x₀)) (DΦ_{t₀} x₀)`
  have hpb_add : ∀ (t₀ h : ℝ) (a b : Fin 4),
      pullbackSym2_4 (Φ_cut (t₀ + h)) g x₀ a b =
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 (Φ_cut t₀) x₀ m a *
            pullbackSym2_4 (Φ_cut h) g (Φ_cut t₀ x₀) m n *
            jacobianMat4 (Φ_cut t₀) x₀ n b := by
    intro t₀ h a b
    have hJ_add : ∀ k c : Fin 4,
        jacobianMat4 (Φ_cut (t₀ + h)) x₀ k c =
          ∑ m : Fin 4, jacobianMat4 (Φ_cut h) (Φ_cut t₀ x₀) k m *
            jacobianMat4 (Φ_cut t₀) x₀ m c := by
      intro k c
      unfold jacobianMat4; simp only [Matrix.of_apply]
      have hfn : (fun z => Φ_cut (t₀ + h) z k) = fun z => Φ_cut h (Φ_cut t₀ z) k := by
        ext z; rw [add_comm t₀ h, hΦ_add h t₀ z]
      rw [hfn]
      have hf1 : DifferentiableAt ℝ (fun y => Φ_cut h y k) (Φ_cut t₀ x₀) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).differentiableAt).comp
          _ (hΦ_t_diff h (Φ_cut t₀ x₀))
      simpa only [jacobianMat4, Matrix.of_apply] using
        pderiv4_comp_vec4 hf1 (hΦ_t_diff t₀ x₀) c
    have hJ_mat : jacobianMat4 (Φ_cut (t₀ + h)) x₀ =
        jacobianMat4 (Φ_cut h) (Φ_cut t₀ x₀) * jacobianMat4 (Φ_cut t₀) x₀ := by
      ext k c; rw [Matrix.mul_apply, hJ_add k c]
    have hpb_mat : pullbackSym2_4 (Φ_cut (t₀ + h)) g x₀ =
        (jacobianMat4 (Φ_cut t₀) x₀).transpose *
          pullbackSym2_4 (Φ_cut h) g (Φ_cut t₀ x₀) *
          jacobianMat4 (Φ_cut t₀) x₀ := by
      unfold pullbackSym2_4
      rw [hJ_mat, Matrix.transpose_mul, add_comm t₀ h, hΦ_add h t₀ x₀]
      simp only [Matrix.mul_assoc]
    rw [hpb_mat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Each matrix entry `t ↦ pullbackSym2_4 (Φ_cut t) g x₀ a b` has zero derivative on `[0, T]`
  ext a b
  let F_ab : ℝ → ℝ := fun t => pullbackSym2_4 (Φ_cut t) g x₀ a b
  have hF_hd0 : ∀ t₀ ∈ Icc 0 T, HasDerivAt F_ab 0 t₀ := by
    intro t₀ ht₀
    let y₀ : Vec4 := Φ_cut t₀ x₀
    have hy₀_U : y₀ ∈ U_kill := htraj t₀ ht₀
    have hy₀_Ω : y₀ ∈ Ω := hU_sub hy₀_U
    have h0_mn : ∀ m n : Fin 4,
        HasDerivAt (fun h : ℝ => pullbackSym2_4 (Φ_cut h) g y₀ m n) 0 0 := by
      intro m n
      exact (hasDerivAt_pullbackSym2_4_zero_eq_lieDeriv4 hg hΦ_cd hΦ_zero
        (fun z μ => by simpa [hΦ_zero z] using hΦ_ode 0 z μ) hy₀_Ω m n).congr_deriv
        (hkill y₀ hy₀_U m n)
    have hsum_h : HasDerivAt
        (fun h : ℝ => ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 (Φ_cut t₀) x₀ m a *
            pullbackSym2_4 (Φ_cut h) g y₀ m n *
            jacobianMat4 (Φ_cut t₀) x₀ n b) 0 0 := by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun n _ =>
          (((h0_mn m n).const_mul (jacobianMat4 (Φ_cut t₀) x₀ m a)).mul_const
            (jacobianMat4 (Φ_cut t₀) x₀ n b))
      exact hd.congr_deriv (by simp)
    let g_sub : ℝ → ℝ := fun t : ℝ => t - t₀
    have hsub : HasDerivAt g_sub 1 t₀ := by
      have hs : HasDerivAt (fun t : ℝ => (1 : ℝ) * t + (-t₀)) ((1 : ℝ) * 1) t₀ :=
        ((hasDerivAt_id t₀).const_mul (1 : ℝ)).add_const (-t₀)
      convert hs using 1
      · ext t; dsimp [g_sub]; ring
      · ring
    have hsum_h' : HasDerivAt
        (fun h : ℝ => ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 (Φ_cut t₀) x₀ m a *
            pullbackSym2_4 (Φ_cut h) g y₀ m n *
            jacobianMat4 (Φ_cut t₀) x₀ n b) 0 (g_sub t₀) := by
      dsimp [g_sub]; rw [sub_self]; exact hsum_h
    have hcomp := HasDerivAt.comp t₀ hsum_h' hsub
    rw [zero_mul] at hcomp
    have hfn_eq : ((fun h : ℝ => ∑ m : Fin 4, ∑ n : Fin 4,
        jacobianMat4 (Φ_cut t₀) x₀ m a *
          pullbackSym2_4 (Φ_cut h) g y₀ m n *
          jacobianMat4 (Φ_cut t₀) x₀ n b) ∘ g_sub) = F_ab := by
      ext t
      dsimp [Function.comp_def, g_sub, F_ab, y₀]
      rw [← hpb_add t₀ (t - t₀) a b, add_sub_cancel]
    rwa [hfn_eq] at hcomp
  have hF_cont : ContinuousOn F_ab (Icc 0 T) :=
    fun t ht => (hF_hd0 t ht).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F_ab (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun t ht =>
      (hF_hd0 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  have hanti1 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont hF_diff fun t ht => by
    rw [interior_Icc] at ht
    rw [(hF_hd0 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
  have hanti2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont.neg hF_diff.neg fun t ht => by
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun s => -F_ab s) (-0) t :=
      (hF_hd0 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).neg
    change deriv (fun s => -F_ab s) t ≤ 0
    rw [hd.deriv]; norm_num
  have hle1 : F_ab T ≤ F_ab 0 := hanti1 ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
  have hle2 : -F_ab T ≤ -F_ab 0 := hanti2 ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
  have hFT_eq : F_ab T = F_ab 0 := by linarith
  have hF0_eq : F_ab 0 = g x₀ a b := by
    dsimp [F_ab]
    have hid : Φ_cut 0 = id := by ext z μ; exact congr_fun (hΦ_zero z) μ
    rw [hid, pullbackSym2_4_apply]
    have hJid : ∀ m c : Fin 4, jacobianMat4 id x₀ m c = if c = m then 1 else 0 := by
      intro m c; unfold jacobianMat4; simp [pderiv4_coord c m x₀, eq_comm]
    simp_rw [hJid]
    simp only [id_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hFT_eq.trans hF0_eq

/-- Convex-ball gluing of local commuting Killing extensions along a compact spatial slice
`C_slice ⊆ closure W_orig` without partition of unity (Radu `arXiv:2609.23872v3`, Lemma 2.9,
eqs. `(2.57)`–`(2.62)`). -/
lemma compact_slice_local_killing_gluing4
    {W_amb W_orig C_slice : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hW_orig : IsOpen W_orig) (_hW_orig_sub : W_orig ⊆ W_amb)
    (hC_cpt : IsCompact C_slice) (_hC_amb : C_slice ⊆ W_amb) (hC_cl : C_slice ⊆ closure W_orig)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {Z_orig : VecField4}
    (h_loc : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ W_amb ∧
      IsKillingField4 Z_q g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_orig x)) :
    ∃ (V₀ : Set Vec3) (Z_loc : VecField4),
      IsOpen V₀ ∧ C_slice ⊆ V₀ ∧ V₀ ⊆ W_amb ∧
      IsKillingField4 Z_loc g (stationaryCylinder4 V₀) ∧
      (∀ q ∈ V₀, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 V₀, lieBracket4 stationaryVec4 Z_loc x = 0) ∧
      (∀ x ∈ stationaryCylinder4 (V₀ ∩ W_orig), Z_loc x = Z_orig x) := by
  have hball_loc : ∀ c : C_slice, ∃ (r : ℝ) (Z_c : VecField4),
      0 < r ∧ ball (c : Vec3) r ⊆ W_amb ∧
      IsKillingField4 Z_c g (stationaryCylinder4 (ball (c : Vec3) r)) ∧
      (∀ y ∈ ball (c : Vec3) r, ∀ t : ℝ, Z_c (spacetimePoint4 t y) = Z_c (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (ball (c : Vec3) r ∩ W_orig), Z_c x = Z_orig x) := by
    intro c
    obtain ⟨W_q, Z_q, hWq_open, hc_Wq, hWq_amb, hZq_kill, hZq_time, hZq_ag⟩ := h_loc c.1 c.2
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hWq_open c.1 hc_Wq
    have hcyl_sub : stationaryCylinder4 (ball (c : Vec3) r) ⊆ stationaryCylinder4 W_q :=
      fun _ hx => hr_sub hx
    exact ⟨r, Z_q, hr, hr_sub.trans hWq_amb,
      ⟨fun μ => (hZq_kill.smooth μ).mono hcyl_sub,
       fun x hx a b => hZq_kill.killing x (hcyl_sub hx) a b⟩,
      fun y hy t => hZq_time y (hr_sub hy) t,
      fun x hx => hZq_ag x ⟨hr_sub hx.1, hx.2⟩⟩
  choose r_c Z_c hr_c hB_amb hZc_kill hZc_time hZc_ag using hball_loc
  obtain ⟨S_fin, hS_cov⟩ := hC_cpt.elim_finite_subcover
    (fun c : C_slice => ball (c : Vec3) (r_c c / 2))
    (fun _ => isOpen_ball)
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (half_pos (hr_c ⟨q, hq⟩))⟩)
  -- Whenever `C_slice` meets `ball c₁ r₁ ∩ ball c₂ r₂`, `Z_{c₁} = Z_{c₂}` on `stationaryCylinder4 (ball c₁ r₁ ∩ ball c₂ r₂)`
  have hoverlap_eq : ∀ (c₁ c₂ : C_slice) {q₀ : Vec3},
      q₀ ∈ C_slice → q₀ ∈ ball (c₁ : Vec3) (r_c c₁) ∩ ball (c₂ : Vec3) (r_c c₂) →
      ∀ x ∈ stationaryCylinder4 (ball (c₁ : Vec3) (r_c c₁) ∩ ball (c₂ : Vec3) (r_c c₂)),
        Z_c c₁ x = Z_c c₂ x := by
    intro c₁ c₂ q₀ hq₀C hq₀B
    let B₁₂ : Set Vec3 := ball (c₁ : Vec3) (r_c c₁) ∩ ball (c₂ : Vec3) (r_c c₂)
    have hB₁₂_open : IsOpen B₁₂ := isOpen_ball.inter isOpen_ball
    obtain ⟨q_w, hqw_B, hqw_W⟩ :=
      mem_closure_iff.mp (hC_cl hq₀C) B₁₂ hB₁₂_open hq₀B
    let U₁₂ : Set Vec4 := stationaryCylinder4 B₁₂
    have hU₁₂_open : IsOpen U₁₂ := isOpen_stationaryCylinder4 hB₁₂_open
    have hB₁₂_conn : IsConnected B₁₂ :=
      ⟨⟨q₀, hq₀B⟩, ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩
    have hU₁₂_conn : IsPreconnected U₁₂ :=
      (isConnected_stationaryCylinder4 hB₁₂_conn).isPreconnected
    have hU₁₂_amb : U₁₂ ⊆ stationaryCylinder4 W_amb :=
      fun _ hx => hB_amb c₁ hx.1
    have hg₁₂ : IsSmoothLorentzianMetric4 g U₁₂ :=
      ⟨hU₁₂_open, fun μ ν => (hg.smooth μ ν).mono hU₁₂_amb,
       fun x hx => hg.lorentzian x (hU₁₂_amb hx)⟩
    let p_w : Vec4 := spacetimePoint4 0 q_w
    have hpw_proj : spatialProj4 p_w = q_w := by
      ext i; simp [p_w, spatialProj4]
    have hpw_U₁₂ : p_w ∈ U₁₂ := by
      change spatialProj4 p_w ∈ B₁₂; rw [hpw_proj]; exact hqw_B
    let U_ag : Set Vec4 := stationaryCylinder4 (B₁₂ ∩ W_orig)
    have hU_ag_open : IsOpen U_ag := isOpen_stationaryCylinder4 (hB₁₂_open.inter hW_orig)
    have hpw_ag : p_w ∈ U_ag := by
      change spatialProj4 p_w ∈ B₁₂ ∩ W_orig; rw [hpw_proj]; exact ⟨hqw_B, hqw_W⟩
    have hev_Z : Z_c c₁ =ᶠ[𝓝 p_w] Z_c c₂ := by
      filter_upwards [hU_ag_open.mem_nhds hpw_ag] with y hy
      rw [hZc_ag c₁ y ⟨hy.1.1, hy.2⟩, hZc_ag c₂ y ⟨hy.1.2, hy.2⟩]
    have hval_eq : Z_c c₁ p_w = Z_c c₂ p_w := hev_Z.self_of_nhds
    have hcov_eq : ∀ a b : Fin 4,
        covDerivCovec4 g (Z_c c₁) p_w a b = covDerivCovec4 g (Z_c c₂) p_w a b := by
      intro a b
      have hlow_pw : ∀ σ : Fin 4,
          covectorLower4 g (Z_c c₁) p_w σ = covectorLower4 g (Z_c c₂) p_w σ := by
        intro σ; unfold covectorLower4; rw [hval_eq]
      unfold covDerivCovec4
      simp_rw [hlow_pw]
      have hlow_ev : (fun y => covectorLower4 g (Z_c c₁) y b) =ᶠ[𝓝 p_w]
          (fun y => covectorLower4 g (Z_c c₂) y b) :=
        hev_Z.mono fun y hy => by dsimp [covectorLower4]; rw [hy]
      rw [pderiv4_eq_of_eventuallyEq hlow_ev a]
    exact killing_eq_on_connected_of_jet_eq hg₁₂ hU₁₂_conn
      ⟨fun μ => ((hZc_kill c₁).smooth μ).mono (fun _ hx => hx.1),
       fun y hy a b => (hZc_kill c₁).killing y hy.1 a b⟩
      ⟨fun μ => ((hZc_kill c₂).smooth μ).mono (fun _ hx => hx.2),
       fun y hy a b => (hZc_kill c₂).killing y hy.2 a b⟩
      hpw_U₁₂ hval_eq hcov_eq
  classical
  let Bad : Finset (C_slice × C_slice) :=
    (S_fin ×ˢ S_fin).filter fun p =>
      ∃ x ∈ stationaryCylinder4 (ball (p.1 : Vec3) (r_c p.1) ∩ ball (p.2 : Vec3) (r_c p.2)),
        Z_c p.1 x ≠ Z_c p.2 x
  let K_bad : Set Vec3 :=
    ⋃ p ∈ Bad, (closedBall (p.1 : Vec3) (r_c p.1 / 2) ∩ closedBall (p.2 : Vec3) (r_c p.2 / 2))
  have hK_bad_closed : IsClosed K_bad :=
    (Bad.isCompact_biUnion fun p _ =>
      (isCompact_closedBall _ _).inter_right isClosed_closedBall).isClosed
  have hC_disj_bad : ∀ q ∈ C_slice, q ∉ K_bad := by
    intro q hq hbad
    obtain ⟨p, hp_bad, hq_cl⟩ := mem_iUnion₂.mp hbad
    obtain ⟨_, x, hx_B, hne⟩ := Finset.mem_filter.mp hp_bad
    have hq_B : q ∈ ball (p.1 : Vec3) (r_c p.1) ∩ ball (p.2 : Vec3) (r_c p.2) :=
      ⟨closedBall_subset_ball (half_lt_self (hr_c p.1)) hq_cl.1,
       closedBall_subset_ball (half_lt_self (hr_c p.2)) hq_cl.2⟩
    exact hne (hoverlap_eq p.1 p.2 hq hq_B x hx_B)
  let V₀ : Set Vec3 := (⋃ c ∈ S_fin, ball (c : Vec3) (r_c c / 2)) \ K_bad
  have hV₀_open : IsOpen V₀ :=
    (isOpen_biUnion fun _ _ => isOpen_ball).sdiff hK_bad_closed
  have hC_sub_V₀ : C_slice ⊆ V₀ := fun q hq => ⟨hS_cov hq, hC_disj_bad q hq⟩
  have hV₀_sub_amb : V₀ ⊆ W_amb := by
    rintro q ⟨hq_u, _⟩
    obtain ⟨c, _, hqc⟩ := mem_iUnion₂.mp hq_u
    exact hB_amb c (ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hqc)
  let Z_loc : VecField4 := fun x =>
    if h : ∃ c ∈ S_fin, spatialProj4 x ∈ ball (c : Vec3) (r_c c / 2) then
      Z_c (Classical.choose h) x
    else
      0
  have hZ_loc_eq_c : ∀ c ∈ S_fin, ∀ {x : Vec4},
      spatialProj4 x ∈ V₀ →
      spatialProj4 x ∈ ball (c : Vec3) (r_c c / 2) →
      Z_loc x = Z_c c x := by
    intro c hcS x hxV₀ hxc
    have hex : ∃ c' ∈ S_fin, spatialProj4 x ∈ ball (c' : Vec3) (r_c c' / 2) := ⟨c, hcS, hxc⟩
    have hd : Z_loc x = Z_c (Classical.choose hex) x := by
      dsimp [Z_loc]; split_ifs; rfl
    rw [hd]
    let c₁ := Classical.choose hex
    obtain ⟨hc₁S, hxc₁⟩ := Classical.choose_spec hex
    by_contra hne
    have hx_B12 : x ∈ stationaryCylinder4
        (ball (c₁ : Vec3) (r_c c₁) ∩ ball (c : Vec3) (r_c c)) :=
      ⟨ball_subset_ball (le_of_lt (half_lt_self (hr_c c₁))) hxc₁,
       ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hxc⟩
    have hp_bad : (c₁, c) ∈ Bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₁S, hcS⟩, ⟨x, hx_B12, hne⟩⟩
    exact hxV₀.2 (mem_iUnion₂.mpr ⟨(c₁, c), hp_bad,
      ball_subset_closedBall hxc₁, ball_subset_closedBall hxc⟩)
  have hZ_loc_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_loc x μ) (stationaryCylinder4 V₀) := by
    intro μ x hx
    obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp hx.1
    let U_c : Set Vec4 := stationaryCylinder4 (V₀ ∩ ball (c : Vec3) (r_c c / 2))
    have hUc_open : IsOpen U_c := isOpen_stationaryCylinder4 (hV₀_open.inter isOpen_ball)
    have hx_Uc : x ∈ U_c := ⟨hx, hxc⟩
    have hev : (fun y => Z_loc y μ) =ᶠ[𝓝 x] (fun y => Z_c c y μ) := by
      filter_upwards [hUc_open.mem_nhds hx_Uc] with y hy
      rw [hZ_loc_eq_c c hcS hy.1 hy.2]
    have hx_Bc : x ∈ stationaryCylinder4 (ball (c : Vec3) (r_c c)) :=
      ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hxc
    exact ((((hZc_kill c).smooth μ).contDiffAt
      ((isOpen_stationaryCylinder4 isOpen_ball).mem_nhds hx_Bc)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hZ_loc_kill : ∀ x ∈ stationaryCylinder4 V₀, ∀ a b : Fin 4,
      lieDerivMetric4 Z_loc g x a b = 0 := by
    intro x hx a b
    obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp hx.1
    let U_c : Set Vec4 := stationaryCylinder4 (V₀ ∩ ball (c : Vec3) (r_c c / 2))
    have hUc_open : IsOpen U_c := isOpen_stationaryCylinder4 (hV₀_open.inter isOpen_ball)
    have hx_Uc : x ∈ U_c := ⟨hx, hxc⟩
    have hev : ∀ ρ : Fin 4, (fun y => Z_loc y ρ) =ᶠ[𝓝 x] (fun y => Z_c c y ρ) := fun ρ => by
      filter_upwards [hUc_open.mem_nhds hx_Uc] with y hy
      rw [hZ_loc_eq_c c hcS hy.1 hy.2]
    unfold lieDerivMetric4
    rw [hZ_loc_eq_c c hcS hx hxc]
    simp_rw [pderiv4_eq_of_eventuallyEq (hev _) a, pderiv4_eq_of_eventuallyEq (hev _) b]
    exact (hZc_kill c).killing x (ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hxc) a b
  have hZ_loc_time : ∀ q ∈ V₀, ∀ t : ℝ,
      Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q) := by
    intro q hq t
    obtain ⟨c, hcS, hqc⟩ := mem_iUnion₂.mp hq.1
    have hpt : ∀ s : ℝ, spatialProj4 (spacetimePoint4 s q) = q := by
      intro s; ext i; simp [spacetimePoint4, spatialProj4]
    rw [hZ_loc_eq_c c hcS (by rw [hpt]; exact hq) (by rw [hpt]; exact hqc),
        hZ_loc_eq_c c hcS (by rw [hpt]; exact hq) (by rw [hpt]; exact hqc),
        hZc_time c q (ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hqc) t]
  have hZ_loc_comm : ∀ x ∈ stationaryCylinder4 V₀,
      lieBracket4 stationaryVec4 Z_loc x = 0 := by
    intro x hx
    ext μ
    unfold lieBracket4 stationaryVec4 basisVec4
    simp only [Fin.sum_univ_four]
    have hp0 : pderiv4 0 (fun y => Z_loc y μ) x = 0 := by
      have hhd : HasDerivAt (fun s : ℝ => Z_loc (x + s • basisVec4 0) μ) 0 0 := by
        have hconst : (fun s : ℝ => Z_loc (x + s • basisVec4 0) μ) =
            fun _ : ℝ => Z_loc (spacetimePoint4 0 (spatialProj4 x)) μ := by
          ext s
          have hdecomp : x + s • basisVec4 0 = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
            ext ν; refine Fin.cases ?_ ?_ ν <;> simp [basisVec4, spacetimePoint4, spatialProj4]
          rw [hdecomp, hZ_loc_time (spatialProj4 x) hx (x 0 + s)]
        rw [hconst]; exact hasDerivAt_const 0 _
      exact pderiv4_eq_of_hasDerivAt
        ((((hZ_loc_cd μ).contDiffAt
          ((isOpen_stationaryCylinder4 hV₀_open).mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero) hhd
    simp [hp0, pderiv4_const]
  have hZ_loc_ag : ∀ x ∈ stationaryCylinder4 (V₀ ∩ W_orig), Z_loc x = Z_orig x := by
    intro x hx
    obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp hx.1.1
    rw [hZ_loc_eq_c c hcS hx.1 hxc]
    exact hZc_ag c x ⟨ball_subset_ball (le_of_lt (half_lt_self (hr_c c))) hxc, hx.2⟩
  exact ⟨V₀, Z_loc, hV₀_open, hC_sub_V₀, hV₀_sub_amb, ⟨hZ_loc_cd, hZ_loc_kill⟩,
    hZ_loc_time, hZ_loc_comm, hZ_loc_ag⟩

private lemma isOpen_compact_interval_tube
    {Ψ : ℝ → Vec3 → Vec3} (hΨ_cont : Continuous (fun p : ℝ × Vec3 => Ψ p.1 p.2))
    {U : Set Vec3} (hU : IsOpen U) (T : ℝ) :
    IsOpen {q ∈ U | ∀ s ∈ Icc 0 T, Ψ s q ∈ U} := by
  rw [Metric.isOpen_iff]
  intro q₀ hq₀
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU q₀ hq₀.1
  have hpre_open : IsOpen ((fun p : ℝ × Vec3 => Ψ p.1 p.2) ⁻¹' U) := hU.preimage hΨ_cont
  have hloc : ∀ s : Icc 0 T, ∃ r > 0,
      ∀ s' ∈ ball s.1 r, ∀ q ∈ ball q₀ r, Ψ s' q ∈ U := by
    intro s
    have hmem : (s.1, q₀) ∈ (fun p : ℝ × Vec3 => Ψ p.1 p.2) ⁻¹' U := hq₀.2 s.1 s.2
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hpre_open (s.1, q₀) hmem
    refine ⟨r, hr, fun s' hs' q hq => @hsub (s', q) ?_⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hs' hq
  choose r_s hr_s hball_s using hloc
  obtain ⟨S_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Icc 0 T => ball s.1 (r_s s))
    (fun _ => isOpen_ball)
    (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hr_s ⟨s, hs⟩)⟩)
  let r_min : ℝ := min r_U (S_fin.fold min 1 r_s)
  have hr_min_pos : 0 < r_min := by
    refine lt_min hr_U ?_
    rw [Finset.lt_fold_min]
    exact ⟨zero_lt_one, fun s _ => hr_s s⟩
  have hr_min_le : ∀ s ∈ S_fin, r_min ≤ r_s s := by
    intro s hs
    refine le_trans (min_le_right _ _) ?_
    by_contra hlt; push Not at hlt
    have h1 : r_s s < S_fin.fold min 1 r_s := hlt
    rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 s hs)
  refine ⟨r_min, hr_min_pos, fun q hq => ?_⟩
  refine ⟨hball_U (ball_subset_ball (min_le_left _ _) hq), fun s hs => ?_⟩
  obtain ⟨s₀, hs₀_mem, hs_ball⟩ := mem_iUnion₂.mp (hS_cov hs)
  exact hball_s s₀ s hs_ball q (ball_subset_ball (hr_min_le s₀ hs₀_mem) hq)

private lemma fixed_point_int_mul_flow4
    {Φ : ℝ → Vec4 → Vec4}
    (h0 : ∀ z : Vec4, Φ 0 z = z)
    (hadd : ∀ θ₁ θ₂ : ℝ, ∀ z : Vec4, Φ (θ₁ + θ₂) z = Φ θ₁ (Φ θ₂ z))
    {P : ℝ} {x₀ : Vec4} (hfix : Φ P x₀ = x₀) (m : ℤ) :
    Φ ((m : ℝ) * P) x₀ = x₀ := by
  have hnat : ∀ n : ℕ, Φ ((n : ℝ) * P) x₀ = x₀ := by
    intro n
    induction n with
    | zero => simpa using h0 x₀
    | succ n ih =>
      have hrew : ((n + 1 : ℕ) : ℝ) * P = P + (n : ℝ) * P := by push_cast; ring
      rw [hrew, hadd P _ x₀, ih, hfix]
  have hneg : ∀ n : ℕ, Φ (-((n : ℝ) * P)) x₀ = x₀ := by
    intro n
    calc Φ (-((n : ℝ) * P)) x₀
        = Φ (-((n : ℝ) * P)) (Φ ((n : ℝ) * P) x₀) := by rw [hnat n]
      _ = Φ (-((n : ℝ) * P) + (n : ℝ) * P) x₀ := (hadd _ _ x₀).symm
      _ = x₀ := by rw [neg_add_cancel, h0 x₀]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · have hrew : ((- (n : ℤ) : ℤ) : ℝ) * P = -((n : ℝ) * P) := by push_cast; ring
    rw [hrew]; exact hneg n

/-- **Compact-Slice `2π`-Periodic Smooth Killing Extension**
(Radu `arXiv:2609.23872v3`, Lemma 2.9, eqs. `(2.57)`–`(2.65)`):
given an effective `2π`-periodic stationary Killing flow `(Z_orig, Φ_orig)` on
`stationaryCylinder4 W_orig`, a compact spatial slice `C_slice ⊆ closure W_orig` inside an open
target neighborhood `U_target ⊆ W_amb`, local time-independent Killing extensions around every
`q ∈ C_slice` agreeing with `Z_orig` on `W_orig`, and forward invariance of `C_slice` under the
projected local Killing flow, there exists an open `2π`-periodic invariant tube
`W_tube ⊆ U_target` containing `C_slice` whose glued flow `(Z_ext, Φ_ext)` on
`stationaryCylinder4 (W_orig ∪ W_tube)` is a complete effective `2π`-periodic Killing flow
agreeing with `(Z_orig, Φ_orig)` on `stationaryCylinder4 W_orig` and preserving connectedness. -/
theorem compact_slice_periodic_killing_extension
    {W_amb W_orig U_target C_slice : Set Vec3}
    (hW_amb : IsOpen W_amb) (hW_orig : IsOpen W_orig) (hW_orig_sub : W_orig ⊆ W_amb)
    (hU_target : IsOpen U_target) (hU_target_sub : U_target ⊆ W_amb)
    (hC_cpt : IsCompact C_slice) (hC_target : C_slice ⊆ U_target)
    (hC_cl : C_slice ⊆ closure W_orig)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {Z_orig : VecField4} {Φ_orig : ℝ → Vec4 → Vec4}
    (horig_flow : IsEffectivePeriodicKillingFlow4 Z_orig Φ_orig g (stationaryCylinder4 W_orig))
    (h_loc : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ W_amb ∧
      IsKillingField4 Z_q g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_orig x))
    (h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ U_target → C_slice ⊆ V →
      IsKillingField4 Z_loc g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z_orig x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ C_slice) :
    ∃ (W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      IsOpen W_tube ∧ C_slice ⊆ W_tube ∧ W_tube ⊆ U_target ∧
      IsEffectivePeriodicKillingFlow4 Z_ext Φ_ext g (stationaryCylinder4 (W_orig ∪ W_tube)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 W_orig, Z_ext x = Z_orig x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ_orig θ x) ∧
      (IsConnected W_orig → IsConnected (W_orig ∪ W_tube)) ∧
      (IsConnected C_slice → IsConnected W_tube) := by
  -- 1. Convex-ball local Killing gluing on an open neighborhood `V₀ ⊆ U_target` of `C_slice`
  obtain ⟨V₀_raw, Z_loc, hV₀_raw_open, hC_V₀_raw, _, hZ_loc_kill_raw,
    hZ_loc_time_raw, hZ_loc_comm_raw, hZ_loc_ag_raw⟩ :=
    compact_slice_local_killing_gluing4 hW_amb hW_orig hW_orig_sub hC_cpt
      (hC_target.trans hU_target_sub) hC_cl hg h_loc
  let V₀ : Set Vec3 := V₀_raw ∩ U_target
  have hV₀_open : IsOpen V₀ := hV₀_raw_open.inter hU_target
  have hC_V₀ : C_slice ⊆ V₀ := fun q hq => ⟨hC_V₀_raw hq, hC_target hq⟩
  have hV₀_target : V₀ ⊆ U_target := inter_subset_right
  have hV₀_amb : V₀ ⊆ W_amb := hV₀_target.trans hU_target_sub
  have hcyl_V₀_sub : stationaryCylinder4 V₀ ⊆ stationaryCylinder4 V₀_raw := fun _ hx => hx.1
  have hZ_loc_kill : IsKillingField4 Z_loc g (stationaryCylinder4 V₀) :=
    ⟨fun μ => (hZ_loc_kill_raw.smooth μ).mono hcyl_V₀_sub,
     fun x hx a b => hZ_loc_kill_raw.killing x (hcyl_V₀_sub hx) a b⟩
  have hZ_loc_time : ∀ q ∈ V₀, ∀ t : ℝ,
      Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q) :=
    fun q hq t => hZ_loc_time_raw q hq.1 t
  have hZ_loc_comm : ∀ x ∈ stationaryCylinder4 V₀, lieBracket4 stationaryVec4 Z_loc x = 0 :=
    fun x hx => hZ_loc_comm_raw x hx.1
  have hZ_loc_ag : ∀ x ∈ stationaryCylinder4 (V₀ ∩ W_orig), Z_loc x = Z_orig x :=
    fun x hx => hZ_loc_ag_raw x ⟨hx.1.1, hx.2⟩
  -- 2. Global cutoff stationary flow `Φ_cut` agreeing with `Z_loc` on `V₁ ⊆ V₀` (`C_slice ⊆ V₁`)
  obtain ⟨V₁, Z_cut, Φ_cut, hV₁_open, hC_V₁, hV₁_V₀,
    hZ_cut_cd, hZ_cut_stat, hZ_cut_V₁, hΦ_cut_cd, hΦ_zero, hΦ_add, hΦ_stat, hΦ_ode⟩ :=
    exists_global_stationary_cutoff_flow4 hV₀_open hC_cpt hC_V₀ hZ_loc_kill.smooth hZ_loc_time
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_nn : 0 ≤ 2 * Real.pi := le_of_lt h2pi_pos
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun s q => spatialProj4 (Φ_cut s (spacetimePoint4 0 q))
  have hΨ₃_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Ψ₃ p.1 p.2) :=
    contDiff_spatialProj4.comp (hΦ_cut_cd.comp
      (contDiff_fst.prodMk (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_snd))))
  have hΨ₃_proj : ∀ (s : ℝ) (x : Vec4), spatialProj4 (Φ_cut s x) = Ψ₃ s (spatialProj4 x) := by
    intro s x
    have hdecomp : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    conv_lhs => rw [hdecomp, hΦ_stat s (x 0) _]
    ext i; simp [Ψ₃, stationaryFlow4, spacetimePoint4, spatialProj4]
  have hΨ₃_zero : ∀ q : Vec3, Ψ₃ 0 q = q := by
    intro q; dsimp [Ψ₃]; rw [hΦ_zero]; ext i; simp [spacetimePoint4, spatialProj4]
  have hΨ₃_add : ∀ (s₁ s₂ : ℝ) (q : Vec3), Ψ₃ (s₁ + s₂) q = Ψ₃ s₁ (Ψ₃ s₂ q) := by
    intro s₁ s₂ q
    dsimp [Ψ₃]
    rw [hΦ_add s₁ s₂ (spacetimePoint4 0 q), hΨ₃_proj s₁ (Φ_cut s₂ (spacetimePoint4 0 q))]
  have hΨ₃_hd : ∀ (s : ℝ) (q : Vec3) (i : Fin 3),
      HasDerivAt (fun u => Ψ₃ u q i) (spatialProj4 (Z_cut (spacetimePoint4 0 (Ψ₃ s q))) i) s := by
    intro s q i
    have hd := hΦ_ode s (spacetimePoint4 0 q) i.succ
    have hZ_eq : Z_cut (Φ_cut s (spacetimePoint4 0 q)) =
        Z_cut (spacetimePoint4 0 (Ψ₃ s q)) := by
      have hdecomp : Φ_cut s (spacetimePoint4 0 q) =
          stationaryFlow4 ((Φ_cut s (spacetimePoint4 0 q)) 0)
            (spacetimePoint4 0 (Ψ₃ s q)) := by
        ext μ; refine Fin.cases ?_ ?_ μ <;> simp [Ψ₃, stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_lhs => rw [hdecomp]
      exact hZ_cut_stat _ _
    rw [hZ_eq] at hd
    exact hd
  -- 3. Forward invariance of `C_slice` under `Ψ₃` on `[0, 2π]`
  have hV₁_target : V₁ ⊆ U_target := hV₁_V₀.trans hV₀_target
  have hZ_loc_kill_V₁ : IsKillingField4 Z_loc g (stationaryCylinder4 V₁) :=
    ⟨fun μ => (hZ_loc_kill.smooth μ).mono (fun _ hx => hV₁_V₀ hx),
     fun x hx a b => hZ_loc_kill.killing x (hV₁_V₀ hx) a b⟩
  have hC_flow_in_C : ∀ q ∈ C_slice, ∀ s ∈ Icc 0 (2 * Real.pi), Ψ₃ s q ∈ C_slice := by
    intro q hq
    let A : Set ℝ := {b ∈ Icc 0 (2 * Real.pi) | ∀ s ∈ Icc 0 b, Ψ₃ s q ∈ C_slice}
    have h0A : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_refl 0, h2pi_nn⟩, fun s hs => ?_⟩
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0, hΨ₃_zero q]; exact hq
    have hA_bdd : BddAbove A := ⟨2 * Real.pi, fun _ hb => hb.1.2⟩
    let b : ℝ := sSup A
    have hb_ge0 : 0 ≤ b := le_csSup hA_bdd h0A
    have hb_le : b ≤ 2 * Real.pi := csSup_le ⟨0, h0A⟩ fun _ hb' => hb'.1.2
    have h_lt_b : ∀ s : ℝ, 0 ≤ s → s < b → Ψ₃ s q ∈ C_slice := by
      intro s hs0 hsb
      obtain ⟨b', hb'A, hsb'⟩ := (lt_csSup_iff hA_bdd ⟨0, h0A⟩).mp hsb
      exact hb'A.2 s ⟨hs0, le_of_lt hsb'⟩
    have hq_cont : Continuous (fun s : ℝ => Ψ₃ s q) :=
      hΨ₃_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hb_C : Ψ₃ b q ∈ C_slice := by
      rcases eq_or_lt_of_le hb_ge0 with hb0 | hb_pos
      · rw [← hb0, hΨ₃_zero q]; exact hq
      · have hne : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot' ⟨0, hb_pos⟩ le_rfl
        have ht : Tendsto (fun s : ℝ => Ψ₃ s q) (𝓝[<] b) (𝓝 (Ψ₃ b q)) :=
          hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[<] b, Ψ₃ s q ∈ C_slice := by
          filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs
          exact h_lt_b s (le_of_lt hs.1) hs.2
        exact hC_cpt.isClosed.mem_of_tendsto ht hev
    have hb_in_A : b ∈ A := by
      refine ⟨⟨hb_ge0, hb_le⟩, fun s hs => ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hb_C
      · exact h_lt_b s hs.1 hlt
    have hb_eq : b = 2 * Real.pi := by
      by_contra hne
      have hb_lt : b < 2 * Real.pi := lt_of_le_of_ne hb_le hne
      have hopen_pre : IsOpen ((fun s : ℝ => Ψ₃ s q) ⁻¹' V₁) := hV₁_open.preimage hq_cont
      obtain ⟨δ₀, hδ₀, hsub_V₁⟩ := Metric.isOpen_iff.mp hopen_pre b (hC_V₁ hb_C)
      let δ : ℝ := min (2 * Real.pi - b) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hb_lt) (half_pos hδ₀)
      have h_in_V₁ : ∀ s ∈ Icc 0 (b + δ), Ψ₃ s q ∈ V₁ := by
        intro s hs
        rcases le_total s b with hsb | hbs
        · exact hC_V₁ (hb_in_A.2 s ⟨hs.1, hsb⟩)
        · apply hsub_V₁
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          have : δ ≤ δ₀ / 2 := min_le_right _ _
          linarith [hs.2]
      have h_in_C_ext : ∀ s ∈ Icc 0 (b + δ), Ψ₃ s q ∈ C_slice :=
        h_inv V₁ Z_loc hV₁_open hV₁_target hC_V₁ hZ_loc_kill_V₁
          (fun y hy t => hZ_loc_time y (hV₁_V₀ hy) t)
          (fun x hx => hZ_loc_ag x ⟨hV₁_V₀ hx.1, hx.2⟩)
          (fun s => Ψ₃ s q) (b + δ) (by linarith)
          (by rw [hΨ₃_zero q]; exact hq)
          h_in_V₁
          (fun s hs i => by
            have hpt_V₁ : spacetimePoint4 0 (Ψ₃ s q) ∈ stationaryCylinder4 V₁ := by
              change spatialProj4 (spacetimePoint4 0 (Ψ₃ s q)) ∈ V₁
              have : spatialProj4 (spacetimePoint4 0 (Ψ₃ s q)) = Ψ₃ s q := by
                ext j; simp [spacetimePoint4, spatialProj4]
              rw [this]; exact h_in_V₁ s hs
            rw [← hZ_cut_V₁ _ hpt_V₁]
            exact hΨ₃_hd s q i)
      have hbd_A : b + δ ∈ A :=
        ⟨⟨by linarith, by have : δ ≤ 2 * Real.pi - b := min_le_left _ _; linarith⟩, h_in_C_ext⟩
      have := le_csSup hA_bdd hbd_A
      linarith
    rw [← hb_eq]; exact hb_in_A.2
  -- 4. Open tube `O₀ ⊆ V₁` keeping `[0, 2π]`-trajectories inside `V₁`, and period-`2π` identity on `O₀ ∩ W_orig`
  let O₀ : Set Vec3 := {q ∈ V₁ | ∀ s ∈ Icc 0 (2 * Real.pi), Ψ₃ s q ∈ V₁}
  have hO₀_open : IsOpen O₀ :=
    isOpen_compact_interval_tube hΨ₃_cd.continuous hV₁_open (2 * Real.pi)
  have hC_O₀ : C_slice ⊆ O₀ :=
    fun q hq => ⟨hC_V₁ hq, fun s hs => hC_V₁ (hC_flow_in_C q hq s hs)⟩
  have hO₀_traj_V₁ : ∀ x ∈ stationaryCylinder4 O₀,
      ∀ s ∈ Icc 0 (2 * Real.pi), Φ_cut s x ∈ stationaryCylinder4 V₁ := by
    intro x hx s hs
    change spatialProj4 (Φ_cut s x) ∈ V₁
    rw [hΨ₃_proj s x]
    exact hx.2 s hs
  -- On `stationaryCylinder4 (O₀ ∩ W_orig)`, `Φ_cut s x = Φ_orig s x` for all `s ∈ [0, 2π]`
  have hΦ_eq_orig_on_O₀ : ∀ x ∈ stationaryCylinder4 (O₀ ∩ W_orig),
      ∀ s ∈ Icc 0 (2 * Real.pi), Φ_cut s x = Φ_orig s x := by
    intro x hx
    let U_orig : Set Vec4 := stationaryCylinder4 W_orig
    have hUo_open : IsOpen U_orig := isOpen_stationaryCylinder4 hW_orig
    have hZ_cd1 : ContDiffOn ℝ 1 Z_cut Set.univ := (hZ_cut_cd.of_le (by simp)).contDiffOn
    have hcont_cut : Continuous (fun s : ℝ => Φ_cut s x) :=
      hΦ_cut_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hcont_orig : Continuous (fun s : ℝ => Φ_orig s x) :=
      continuous_pi fun μ => continuous_iff_continuousAt.mpr fun s =>
        (horig_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hUo_open hx.2 s μ).continuousAt
    let A : Set ℝ :=
      {b ∈ Icc 0 (2 * Real.pi) | ∀ s ∈ Icc 0 b, Φ_cut s x = Φ_orig s x}
    have h0A : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_refl 0, h2pi_nn⟩, fun s hs => ?_⟩
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0, hΦ_zero x, horig_flow.flow_zero x hx.2]
    have hA_bdd : BddAbove A := ⟨2 * Real.pi, fun _ hb => hb.1.2⟩
    let b : ℝ := sSup A
    have hb_ge0 : 0 ≤ b := le_csSup hA_bdd h0A
    have hb_le : b ≤ 2 * Real.pi := csSup_le ⟨0, h0A⟩ fun _ hb' => hb'.1.2
    have h_lt_b : ∀ s : ℝ, 0 ≤ s → s < b → Φ_cut s x = Φ_orig s x := by
      intro s hs0 hsb
      obtain ⟨b', hb'A, hsb'⟩ := (lt_csSup_iff hA_bdd ⟨0, h0A⟩).mp hsb
      exact hb'A.2 s ⟨hs0, le_of_lt hsb'⟩
    have hb_eq_pt : Φ_cut b x = Φ_orig b x := by
      rcases eq_or_lt_of_le hb_ge0 with hb0 | hb_pos
      · rw [← hb0, hΦ_zero x, horig_flow.flow_zero x hx.2]
      · have hne : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot' ⟨0, hb_pos⟩ le_rfl
        have ht1 : Tendsto (fun s : ℝ => Φ_cut s x) (𝓝[<] b) (𝓝 (Φ_cut b x)) :=
          hcont_cut.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun s : ℝ => Φ_orig s x) (𝓝[<] b) (𝓝 (Φ_orig b x)) :=
          hcont_orig.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun s : ℝ => Φ_cut s x) =ᶠ[𝓝[<] b] (fun s : ℝ => Φ_orig s x) := by
          filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs
          exact h_lt_b s (le_of_lt hs.1) hs.2
        exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    have hb_in_A : b ∈ A := by
      refine ⟨⟨hb_ge0, hb_le⟩, fun s hs => ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hb_eq_pt
      · exact h_lt_b s hs.1 hlt
    have hb_eq_2pi : b = 2 * Real.pi := by
      by_contra hne
      have hb_lt : b < 2 * Real.pi := lt_of_le_of_ne hb_le hne
      -- Both `Φ_orig b x ∈ U_orig` and `Φ_orig b x = Φ_cut b x ∈ stationaryCylinder4 V₁`!
      have hy_orig : Φ_orig b x ∈ U_orig := horig_flow.flow_maps b x hx.2
      have hy_V₁ : Φ_orig b x ∈ stationaryCylinder4 V₁ := by
        rw [← hb_eq_pt]; exact hO₀_traj_V₁ x hx.1 b ⟨hb_ge0, hb_le⟩
      have hopen_pre : IsOpen ((fun s : ℝ => Φ_orig s x) ⁻¹' (stationaryCylinder4 V₁ ∩ U_orig)) :=
        ((isOpen_stationaryCylinder4 hV₁_open).inter hUo_open).preimage hcont_orig
      obtain ⟨δ₀, hδ₀, hsub_inter⟩ := Metric.isOpen_iff.mp hopen_pre b ⟨hy_V₁, hy_orig⟩
      let δ : ℝ := min (2 * Real.pi - b) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hb_lt) (half_pos hδ₀)
      have horig_in : ∀ s ∈ Icc b (b + δ),
          Φ_orig s x ∈ stationaryCylinder4 V₁ ∩ U_orig := by
        intro s hs
        apply hsub_inter
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : δ ≤ δ₀ / 2 := min_le_right _ _
        linarith [hs.2]
      have hode_eq : ∀ s ∈ Icc b (b + δ), Φ_cut s x = Φ_orig s x :=
        ode_unique_on_Icc isOpen_univ hZ_cd1 ⟨le_refl b, by linarith⟩
          (fun _ _ => trivial) (fun _ _ => trivial)
          (fun s _ μ => hΦ_ode s x μ)
          (fun s hs μ => by
            obtain ⟨hsV₁, hsUo⟩ := horig_in s hs
            have hZ_eq : Z_cut (Φ_orig s x) = Z_orig (Φ_orig s x) := by
              rw [hZ_cut_V₁ _ hsV₁, hZ_loc_ag _ ⟨hV₁_V₀ hsV₁, hsUo⟩]
            rw [hZ_eq]
            exact horig_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hUo_open hx.2 s μ)
          hb_eq_pt
      have hbd_A : b + δ ∈ A := by
        refine ⟨⟨by linarith, by have : δ ≤ 2 * Real.pi - b := min_le_left _ _; linarith⟩,
          fun s hs => ?_⟩
        rcases le_total s b with hsb | hbs
        · exact hb_in_A.2 s ⟨hs.1, hsb⟩
        · exact hode_eq s ⟨hbs, hs.2⟩
      have := le_csSup hA_bdd hbd_A
      linarith
    rw [← hb_eq_2pi]; exact hb_in_A.2
  have hΦ_2pi_on_O₀_orig : ∀ x ∈ stationaryCylinder4 (O₀ ∩ W_orig),
      Φ_cut (2 * Real.pi) x = x := by
    intro x hx
    rw [hΦ_eq_orig_on_O₀ x hx (2 * Real.pi) ⟨h2pi_nn, le_refl _⟩]
    exact horig_flow.flow_period x hx.2
  -- 5. Propagate `Φ_cut (2π) = id` across a union of connected open balls `O ⊆ O₀` covering `C_slice`
  have hΦ_2pi_cd : ContDiff ℝ (⊤ : ℕ∞) (Φ_cut (2 * Real.pi)) :=
    hΦ_cut_cd.comp (contDiff_const.prodMk contDiff_id)
  have hE2pi_cont : Continuous (isometryEnergy4 (Φ_cut (2 * Real.pi))) := by
    unfold isometryEnergy4
    have hJ_cont : ∀ m b : Fin 4,
        Continuous (fun x : Vec4 => jacobianMat4 (Φ_cut (2 * Real.pi)) x m b) := by
      intro m b
      have hcm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => Φ_cut (2 * Real.pi) x m) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff).comp hΦ_2pi_cd
      unfold jacobianMat4; simp only [Matrix.of_apply]
      rw [continuous_iff_continuousAt]
      intro x
      exact (contDiffAt_pderiv4 (n := 1) b (hcm.contDiffAt) (by simp)).continuousAt
    refine (continuous_finsetSum _ fun m _ => ?_).add
      (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun b _ => ?_)
    · exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff).comp
        hΦ_2pi_cd).continuous.sub (continuous_apply m)).pow 2
    · exact ((hJ_cont m b).sub continuous_const).pow 2
  have hE2pi_zero_on_O₀_orig : ∀ x ∈ stationaryCylinder4 (O₀ ∩ W_orig),
      isometryEnergy4 (Φ_cut (2 * Real.pi)) x = 0 := by
    intro x hx
    have hU_open : IsOpen (stationaryCylinder4 (O₀ ∩ W_orig)) :=
      isOpen_stationaryCylinder4 (hO₀_open.inter hW_orig)
    have hev : Φ_cut (2 * Real.pi) =ᶠ[𝓝 x] id := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hΦ_2pi_on_O₀_orig y hy
    have hJ_eq : ∀ m b : Fin 4,
        jacobianMat4 (Φ_cut (2 * Real.pi)) x m b = (1 : Matrix (Fin 4) (Fin 4) ℝ) m b := by
      intro m b
      unfold jacobianMat4; simp only [Matrix.of_apply]
      have hev_m : (fun y : Vec4 => Φ_cut (2 * Real.pi) y m) =ᶠ[𝓝 x] (fun y : Vec4 => y m) :=
        hev.mono fun y hy => congr_fun hy m
      rw [pderiv4_eq_of_eventuallyEq hev_m b, pderiv4_coord b m x]
      simp [Matrix.one_apply]
    unfold isometryEnergy4
    simp [hΦ_2pi_on_O₀_orig x hx, hJ_eq]
  have hE2pi_zero_on_C : ∀ c ∈ C_slice,
      isometryEnergy4 (Φ_cut (2 * Real.pi)) (spacetimePoint4 0 c) = 0 := by
    intro c hc
    have hc_cl_inter : spacetimePoint4 0 c ∈ closure (stationaryCylinder4 (O₀ ∩ W_orig)) := by
      rw [_root_.mem_closure_iff]
      intro U hU hpU
      have hsp_cont : Continuous (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
      have hW_open : IsOpen ((spacetimePoint4 0) ⁻¹' U ∩ O₀) :=
        (hU.preimage hsp_cont).inter hO₀_open
      obtain ⟨q_w, ⟨hqw_U, hqw_O₀⟩, hqw_W⟩ :=
        _root_.mem_closure_iff.mp (hC_cl hc) _ hW_open ⟨hpU, hC_O₀ hc⟩
      refine ⟨spacetimePoint4 0 q_w, hqw_U, ?_⟩
      change spatialProj4 (spacetimePoint4 0 q_w) ∈ O₀ ∩ W_orig
      have : spatialProj4 (spacetimePoint4 0 q_w) = q_w := by
        ext i; simp [spacetimePoint4, spatialProj4]
      rw [this]; exact ⟨hqw_O₀, hqw_W⟩
    have hclosed0 : IsClosed {y : Vec4 | isometryEnergy4 (Φ_cut (2 * Real.pi)) y = 0} :=
      isClosed_eq hE2pi_cont continuous_const
    exact closure_minimal hE2pi_zero_on_O₀_orig hclosed0 hc_cl_inter
  -- Cover `C_slice` by balls `ball c δ_c ⊆ O₀` (`c ∈ C_slice`)
  have hδ_O₀ : ∀ c : C_slice, ∃ δ > 0, ball (c : Vec3) δ ⊆ O₀ :=
    fun c => Metric.isOpen_iff.mp hO₀_open c.1 (hC_O₀ c.2)
  choose δ_c hδ_c hB_O₀ using hδ_O₀
  let O : Set Vec3 := ⋃ c : C_slice, ball (c : Vec3) (δ_c c)
  have hO_open : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  have hC_O : C_slice ⊆ O :=
    fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hδ_c ⟨q, hq⟩)⟩
  have hO_sub_O₀ : O ⊆ O₀ := iUnion_subset fun c => hB_O₀ c
  have hZ_cut_kill_V₁ : ∀ y ∈ stationaryCylinder4 V₁, ∀ μ ν : Fin 4,
      lieDerivMetric4 Z_cut g y μ ν = 0 := by
    intro y hy μ ν
    have hopen_V₁ : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
    have hev : ∀ ρ : Fin 4, (fun z => Z_cut z ρ) =ᶠ[𝓝 y] (fun z => Z_loc z ρ) := fun ρ => by
      filter_upwards [hopen_V₁.mem_nhds hy] with z hz
      rw [hZ_cut_V₁ z hz]
    unfold lieDerivMetric4
    rw [hZ_cut_V₁ y hy]
    simp_rw [pderiv4_eq_of_eventuallyEq (hev _) μ, pderiv4_eq_of_eventuallyEq (hev _) ν]
    exact hZ_loc_kill.killing y (hV₁_V₀ hy) μ ν
  have hΦ_2pi_on_O : ∀ x ∈ stationaryCylinder4 O, Φ_cut (2 * Real.pi) x = x := by
    intro x hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    let U_c : Set Vec4 := stationaryCylinder4 (ball (c : Vec3) (δ_c c))
    have hUc_open : IsOpen U_c := isOpen_stationaryCylinder4 isOpen_ball
    have hBc_conn : IsConnected (ball (c : Vec3) (δ_c c)) :=
      ⟨⟨c.1, mem_ball_self (hδ_c c)⟩, (convex_ball _ _).isPreconnected⟩
    have hUc_conn : IsPreconnected U_c :=
      (isConnected_stationaryCylinder4 hBc_conn).isPreconnected
    have hUc_sub_O₀ : U_c ⊆ stationaryCylinder4 O₀ := fun _ hy => hB_O₀ c hy
    have hV₁_amb : stationaryCylinder4 V₁ ⊆ stationaryCylinder4 W_amb :=
      fun _ hy => hV₀_amb (hV₁_V₀ hy)
    have hUc_amb : U_c ⊆ stationaryCylinder4 W_amb :=
      fun _ hy => hV₁_amb (hUc_sub_O₀ hy).1
    have hmaps_Uc : MapsTo (Φ_cut (2 * Real.pi)) U_c (stationaryCylinder4 W_amb) :=
      fun y hy => hV₁_amb (hO₀_traj_V₁ y (hUc_sub_O₀ hy) (2 * Real.pi) ⟨h2pi_nn, le_refl _⟩)
    have hiso_Uc : ∀ y ∈ U_c, pullbackSym2_4 (Φ_cut (2 * Real.pi)) g y = g y :=
      fun y hy => pullbackSym2_4_eq_of_killing_trajectory4 hg hV₁_amb hΦ_cut_cd hΦ_zero
        hΦ_add hΦ_ode hZ_cut_kill_V₁ h2pi_nn (hO₀_traj_V₁ y (hUc_sub_O₀ hy))
    let p_c : Vec4 := spacetimePoint4 0 c.1
    have hpc_Uc : p_c ∈ U_c := by
      change spatialProj4 p_c ∈ ball c.1 (δ_c c)
      have : spatialProj4 p_c = c.1 := by ext i; simp [p_c, spatialProj4]
      rw [this]; exact mem_ball_self (hδ_c c)
    have hEc0 : isometryEnergy4 (Φ_cut (2 * Real.pi)) p_c = 0 := hE2pi_zero_on_C c.1 c.2
    have hfix_c : Φ_cut (2 * Real.pi) p_c = p_c := by
      ext m
      have h0 : (Φ_cut (2 * Real.pi) p_c m - p_c m) ^ 2 = 0 := le_antisymm
        (le_trans (Finset.single_le_sum
            (f := fun k => (Φ_cut (2 * Real.pi) p_c k - p_c k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
          (le_trans (le_add_of_nonneg_right
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (le_of_eq hEc0)))
        (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hjac_c : jacobianMat4 (Φ_cut (2 * Real.pi)) p_c = 1 := by
      ext m b
      have h1 : (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m b -
          (1 : Matrix (Fin 4) (Fin 4) ℝ) m b) ^ 2 ≤
          ∑ b' : Fin 4, (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m b' -
            (1 : Matrix (Fin 4) (Fin 4) ℝ) m b') ^ 2 :=
        Finset.single_le_sum
          (f := fun b' => (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m b' -
            (1 : Matrix (Fin 4) (Fin 4) ℝ) m b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : (∑ b' : Fin 4, (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m b' -
            (1 : Matrix (Fin 4) (Fin 4) ℝ) m b') ^ 2) ≤
          ∑ m' : Fin 4, ∑ b' : Fin 4, (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m' b' -
            (1 : Matrix (Fin 4) (Fin 4) ℝ) m' b') ^ 2 :=
        Finset.single_le_sum
          (f := fun m' => ∑ b' : Fin 4, (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m' b' -
            (1 : Matrix (Fin 4) (Fin 4) ℝ) m' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      have h0 : (jacobianMat4 (Φ_cut (2 * Real.pi)) p_c m b -
          (1 : Matrix (Fin 4) (Fin 4) ℝ) m b) ^ 2 = 0 := le_antisymm
        ((h1.trans h2).trans ((le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq hEc0)))
        (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hΦ2_cd2 : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun y => Φ_cut (2 * Real.pi) y m) U_c :=
      fun m => ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff).comp
        hΦ_2pi_cd).of_le (by simp)).contDiffOn
    exact isometry_eq_id_on_connected_of_fix_and_jacobian_one4 hg hUc_open hUc_conn hUc_amb
      hΦ2_cd2 hmaps_Uc hiso_Uc hpc_Uc hfix_c hjac_c x hxc
  -- 6. Build the `2π`-periodic invariant open tube `W_tube := ⋃_{s ∈ [0, 2π]} Ψ₃ s '' O''`
  let O' : Set Vec3 := {q ∈ O | ∀ s ∈ Icc 0 (2 * Real.pi), Ψ₃ s q ∈ O}
  have hO'_open : IsOpen O' :=
    isOpen_compact_interval_tube hΨ₃_cd.continuous hO_open (2 * Real.pi)
  have hC_O' : C_slice ⊆ O' :=
    fun q hq => ⟨hC_O hq, fun s hs => hC_O (hC_flow_in_C q hq s hs)⟩
  have hρ_O' : ∀ c : C_slice, ∃ ρ > 0, ball (c : Vec3) ρ ⊆ O' :=
    fun c => Metric.isOpen_iff.mp hO'_open c.1 (hC_O' c.2)
  choose ρ_c hρ_c hB_O' using hρ_O'
  let O'' : Set Vec3 := ⋃ c : C_slice, ball (c : Vec3) (ρ_c c)
  have hO''_open : IsOpen O'' := isOpen_iUnion fun _ => isOpen_ball
  have hC_O'' : C_slice ⊆ O'' :=
    fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hρ_c ⟨q, hq⟩)⟩
  have hO''_sub_O' : O'' ⊆ O' := iUnion_subset fun c => hB_O' c
  let W_tube : Set Vec3 := ⋃ s ∈ Icc 0 (2 * Real.pi), (Ψ₃ s) '' O''
  have hΨ_img_open : ∀ s : ℝ, IsOpen ((Ψ₃ s) '' O'') := by
    intro s
    have himg_eq : (Ψ₃ s) '' O'' = (Ψ₃ (-s)) ⁻¹' O'' := by
      ext q; constructor
      · rintro ⟨q₀, hq₀, rfl⟩
        show Ψ₃ (-s) (Ψ₃ s q₀) ∈ O''
        rw [← hΨ₃_add (-s) s q₀, neg_add_cancel, hΨ₃_zero]; exact hq₀
      · intro hq
        refine ⟨Ψ₃ (-s) q, hq, ?_⟩
        rw [← hΨ₃_add s (-s) q, add_neg_cancel, hΨ₃_zero]
    rw [himg_eq]
    exact hO''_open.preimage (hΨ₃_cd.continuous.comp (continuous_const.prodMk continuous_id))
  have hW_tube_open : IsOpen W_tube := isOpen_biUnion fun s _ => hΨ_img_open s
  have hO''_sub_tube : O'' ⊆ W_tube := by
    intro q hq
    refine mem_iUnion₂.mpr ⟨0, ⟨le_refl 0, h2pi_nn⟩, ⟨q, hq, hΨ₃_zero q⟩⟩
  have hC_tube : C_slice ⊆ W_tube := hC_O''.trans hO''_sub_tube
  have hW_tube_sub_O : W_tube ⊆ O := by
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨hs, rfl⟩, q, hq, rfl⟩
    exact (hO''_sub_O' hq).2 s hs
  have hW_tube_sub_V₁ : W_tube ⊆ V₁ := hW_tube_sub_O.trans (fun _ hq => (hO_sub_O₀ hq).1)
  have hW_tube_target : W_tube ⊆ U_target := hW_tube_sub_V₁.trans hV₁_target
  -- Verify `IsPeriodicKillingFlow4 Z_cut Φ_cut g (stationaryCylinder4 W_tube)`
  have hΦ_tube_maps : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_cut θ x ∈ stationaryCylinder4 W_tube := by
    intro θ x hx
    change spatialProj4 (Φ_cut θ x) ∈ W_tube
    rw [hΨ₃_proj θ x]
    obtain ⟨s, hs, q, hqO'', hqx⟩ := mem_iUnion₂.mp hx
    rw [← hqx, ← hΨ₃_add θ s q]
    let m : ℤ := Int.floor ((θ + s) / (2 * Real.pi))
    let r : ℝ := (θ + s) - (m : ℝ) * (2 * Real.pi)
    have hr_Icc : r ∈ Icc 0 (2 * Real.pi) := by
      have hfl_le : (m : ℝ) ≤ (θ + s) / (2 * Real.pi) := Int.floor_le _
      have hfl_lt : (θ + s) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 := (le_div_iff₀ h2pi_pos).mp hfl_le
      have h2 := (div_lt_iff₀ h2pi_pos).mp hfl_lt
      exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hq_O : spacetimePoint4 0 q ∈ stationaryCylinder4 O := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ O
      have : spatialProj4 (spacetimePoint4 0 q) = q := by ext i; simp [spatialProj4]
      rw [this]; exact (hO''_sub_O' hqO'').1
    have hfix_q : Φ_cut (2 * Real.pi) (spacetimePoint4 0 q) = spacetimePoint4 0 q :=
      hΦ_2pi_on_O _ hq_O
    have hfix_m : Φ_cut ((m : ℝ) * (2 * Real.pi)) (spacetimePoint4 0 q) = spacetimePoint4 0 q :=
      fixed_point_int_mul_flow4 hΦ_zero hΦ_add hfix_q m
    have hΨ_eq_r : Ψ₃ (θ + s) q = Ψ₃ r q := by
      have hrew : θ + s = r + (m : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
      dsimp [Ψ₃]
      rw [hrew, hΦ_add r _ (spacetimePoint4 0 q), hfix_m]
    rw [hΨ_eq_r]
    exact mem_iUnion₂.mpr ⟨r, hr_Icc, ⟨q, hqO'', rfl⟩⟩
  have hΦ_tube_period : ∀ x ∈ stationaryCylinder4 W_tube, Φ_cut (2 * Real.pi) x = x :=
    fun x hx => hΦ_2pi_on_O x (hW_tube_sub_O hx)
  have htube_sub_V₀ : stationaryCylinder4 W_tube ⊆ stationaryCylinder4 V₀ :=
    fun _ hx => hV₁_V₀ (hW_tube_sub_V₁ hx)
  have htube_sub_V₁ : stationaryCylinder4 W_tube ⊆ stationaryCylinder4 V₁ :=
    fun _ hx => hW_tube_sub_V₁ hx
  have hopen_cyl_V₁ : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
  have htube_flow : IsPeriodicKillingFlow4 Z_cut Φ_cut g (stationaryCylinder4 W_tube) :=
    { killing :=
        ⟨fun μ => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).comp
            hZ_cut_cd).contDiffOn,
         fun x hx a b => hZ_cut_kill_V₁ x (htube_sub_V₁ hx) a b⟩
      commutes_stationary := fun x hx => by
        have hxV₁ : x ∈ stationaryCylinder4 V₁ := htube_sub_V₁ hx
        have hev : ∀ ρ : Fin 4, (fun y => Z_cut y ρ) =ᶠ[𝓝 x] (fun y => Z_loc y ρ) := fun ρ => by
          filter_upwards [hopen_cyl_V₁.mem_nhds hxV₁] with y hy
          rw [hZ_cut_V₁ y hy]
        ext σ; unfold lieBracket4
        rw [hZ_cut_V₁ x hxV₁]
        have hcongr : ∀ μ : Fin 4, pderiv4 μ (fun y => Z_cut y σ) x =
            pderiv4 μ (fun y => Z_loc y σ) x :=
          fun μ => pderiv4_eq_of_eventuallyEq (hev σ) μ
        simp_rw [hcongr]
        exact congr_fun (hZ_loc_comm x (htube_sub_V₀ hx)) σ
      flow_smooth := fun μ =>
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).comp
          hΦ_cut_cd).contDiffOn
      flow_maps := hΦ_tube_maps
      flow_zero := fun x _ => hΦ_zero x
      flow_add := fun θ₁ θ₂ x _ => hΦ_add θ₁ θ₂ x
      flow_stationary := fun θ s x _ => hΦ_stat θ s x
      flow_generator := fun x _ μ => by
        simpa [hΦ_zero x] using (hΦ_ode 0 x μ).deriv
      flow_period := hΦ_tube_period }
  -- 7. Glue `(W_orig, Z_orig, Φ_orig)` and `(W_tube, Z_cut, Φ_cut)` via `periodic_killing_flow_union4`
  have hagree_tube : ∀ x ∈ stationaryCylinder4 (W_orig ∩ W_tube), Z_orig x = Z_cut x := by
    intro x hx
    rw [hZ_cut_V₁ x (hW_tube_sub_V₁ hx.2),
        hZ_loc_ag x ⟨hV₁_V₀ (hW_tube_sub_V₁ hx.2), hx.1⟩]
  obtain ⟨Z_ext, Φ_ext, hext_flow, hag_orig, hag_tube⟩ :=
    periodic_killing_flow_union4 hW_orig hW_tube_open horig_flow htube_flow hagree_tube
  -- 8. Connectedness of `W_orig ∪ W_tube` and `W_tube`
  -- Every `y ∈ W_tube` lies in a connected subset `K_y ⊆ W_tube` meeting both `C_slice` and `W_orig`
  have h_tube_piece : ∀ y ∈ W_tube,
      ∃ (c : C_slice) (K_y : Set Vec3),
        IsConnected K_y ∧ K_y ⊆ W_tube ∧ y ∈ K_y ∧ c.1 ∈ K_y ∧ (K_y ∩ W_orig).Nonempty := by
    intro y hy
    obtain ⟨s, hs, q, hqO'', rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨c, hqc_ball⟩ := mem_iUnion.mp hqO''
    let B_c : Set Vec3 := ball (c : Vec3) (ρ_c c)
    let γ_q : Set Vec3 := (fun τ => Ψ₃ τ q) '' Icc 0 s
    let K_y : Set Vec3 := B_c ∪ γ_q
    have hBc_conn : IsConnected B_c :=
      ⟨⟨c.1, mem_ball_self (hρ_c c)⟩, (convex_ball _ _).isPreconnected⟩
    have hγ_conn : IsConnected γ_q :=
      (isConnected_Icc hs.1).image _
        (hΨ₃_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hq_inter : (B_c ∩ γ_q).Nonempty :=
      ⟨q, hqc_ball, ⟨0, ⟨le_refl 0, hs.1⟩, hΨ₃_zero q⟩⟩
    have hKy_conn : IsConnected K_y := hBc_conn.union hq_inter hγ_conn
    have hKy_sub : K_y ⊆ W_tube := by
      rintro z (hzB | ⟨τ, hτ, rfl⟩)
      · exact hO''_sub_tube (mem_iUnion.mpr ⟨c, hzB⟩)
      · exact mem_iUnion₂.mpr ⟨τ, ⟨hτ.1, le_trans hτ.2 hs.2⟩, ⟨q, hqO'', rfl⟩⟩
    have hBc_meets_W : (B_c ∩ W_orig).Nonempty :=
      _root_.mem_closure_iff.mp (hC_cl c.2) B_c isOpen_ball (mem_ball_self (hρ_c c))
    obtain ⟨w, hwB, hwW⟩ := hBc_meets_W
    exact ⟨c, K_y, hKy_conn, hKy_sub,
      Or.inr ⟨s, ⟨hs.1, le_refl s⟩, rfl⟩,
      Or.inl (mem_ball_self (hρ_c c)),
      ⟨w, Or.inl hwB, hwW⟩⟩
  -- Helper: a set `X` is connected if some connected `Base ⊆ X` meets a connected piece around every `z ∈ X`
  have hconn_of_base : ∀ {X Base : Set Vec3},
      IsConnected Base → Base ⊆ X →
      (∀ z ∈ X, ∃ M : Set Vec3, IsConnected M ∧ M ⊆ X ∧ z ∈ M ∧ (Base ∩ M).Nonempty) →
      IsConnected X := by
    intro X Base hBase hBase_sub hpiece
    obtain ⟨b₀, hb₀⟩ := hBase.nonempty
    refine ⟨⟨b₀, hBase_sub hb₀⟩, fun U V hU hV hcov hXU hXV => ?_⟩
    obtain ⟨z₁, hz₁X, hz₁U⟩ := hXU
    obtain ⟨z₂, hz₂X, hz₂V⟩ := hXV
    obtain ⟨M₁, hM₁_conn, hM₁_sub, hz₁M₁, hBM₁⟩ := hpiece z₁ hz₁X
    obtain ⟨M₂, hM₂_conn, hM₂_sub, hz₂M₂, hBM₂⟩ := hpiece z₂ hz₂X
    let S : Set Vec3 := (Base ∪ M₁) ∪ M₂
    have hBM₁_conn : IsConnected (Base ∪ M₁) := hBase.union hBM₁ hM₁_conn
    have hS_inter : ((Base ∪ M₁) ∩ M₂).Nonempty :=
      let ⟨w, hwB, hwM₂⟩ := hBM₂; ⟨w, Or.inl hwB, hwM₂⟩
    have hS_conn : IsPreconnected S := (hBM₁_conn.union hS_inter hM₂_conn).isPreconnected
    have hS_sub : S ⊆ X :=
      union_subset (union_subset hBase_sub hM₁_sub) hM₂_sub
    obtain ⟨w, hwS, hwUV⟩ := hS_conn U V hU hV (hS_sub.trans hcov)
      ⟨z₁, Or.inl (Or.inr hz₁M₁), hz₁U⟩ ⟨z₂, Or.inr hz₂M₂, hz₂V⟩
    exact ⟨w, hS_sub hwS, hwUV⟩
  have hconn_union : IsConnected W_orig → IsConnected (W_orig ∪ W_tube) := by
    intro hWo
    refine hconn_of_base hWo subset_union_left fun z hz => ?_
    rcases hz with hzW | hzT
    · obtain ⟨w, hw⟩ := hWo.nonempty
      exact ⟨W_orig, hWo, subset_union_left, hzW, ⟨w, hw, hw⟩⟩
    · obtain ⟨_, K_z, hKz_conn, hKz_sub, hzK, _, ⟨w, hwK, hwW⟩⟩ := h_tube_piece z hzT
      exact ⟨K_z, hKz_conn, hKz_sub.trans subset_union_right, hzK, ⟨w, hwW, hwK⟩⟩
  have hconn_tube : IsConnected C_slice → IsConnected W_tube := by
    intro hC_conn
    refine hconn_of_base hC_conn hC_tube fun z hzT => ?_
    obtain ⟨c, K_z, hKz_conn, hKz_sub, hzK, hcK, _⟩ := h_tube_piece z hzT
    exact ⟨K_z, hKz_conn, hKz_sub, hzK, ⟨c.1, c.2, hcK⟩⟩
  exact ⟨W_tube, Z_ext, Φ_ext, hW_tube_open, hC_tube, hW_tube_target, hext_flow,
    fun θ x hx => by rw [(hag_tube x hx).2 θ]; exact hΦ_tube_maps θ x hx,
    hag_orig, hconn_union, hconn_tube⟩

end TruthMines.DegenerateErgoregionKillingExtension








